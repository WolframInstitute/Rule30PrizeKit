module

public import Ruliology.CellularAutomata.Rule30ColumnPeriods
public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Rule 30 periods from pairs of runs

For a full-line initial row with a leftmost black cell, every eventual column
period P with at most R cyclic changes satisfies P ≤ (R+1) 2^(3R+30).
The single-seed center is included. Problem 1 remains open.

Use the resets and eastern strip of Rule30EpisodeDoublings. Western parity
confines the late rows without a reset in a white run to three successive
dates. Together with the preceding black run this costs at most three
doublings. A finite lift turns this into a bound on the changes before a
black interval. Two returns then force a delay, even for arbitrary seeds.

The period argument follows Rule30ColumnPeriods. At a masked mismatch we
choose the earliest change within a distance justified by its change count.
A preceding run would give an earlier such change if P exceeded the bound.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SparseReturns

open Rule30Realization (evol seed evol_seed)
open Rule30InverseSpatialPeriod (Period)
open Rule30ZeroBoundaryBarriers (evol_shift_all)
open Rule30VacuumGapPeriodLocks (evol_add)
open Rule30MarkedPeriods (trace visits visits_step visits_mono)
open Rule30MarkedPeriods.Rule30RunBound (flips change flips_append flips_succ flips_cons flips_mono flips_period)
open Rule30ColumnPeriods (col same_of_no_change)
open Rule30EpisodeDoublings (Covers)

namespace SlabBudget

open Rule30VacuumGapPeriodLocks (Q iterQ evol_left_zero packCollar packCollar_evol_eq_iterQ)
open Rule30MarkedPeriods (has_black reaches)
open Rule30MarkedPeriods.Rule30WhiteEpisode (clamp first_east arrive cut cut_off cut_agrees packed)
open Rule30EpisodeDoublings

set_option maxHeartbeats 1000000

variable {x : Int → Bool}

theorem west (x : Int → Bool) (t : Nat) (j : Int) :
    evol x t (j-1) = xor (evol x (t+1) j) (evol x t j || evol x t (j+1)) :=
  Rule30Realization.rule_left _ _ _

/-- Four consecutive black readings expose 010 to the west on the first date. -/
theorem black_four (t : Nat) (h : ∀ s, t ≤ s → s ≤ t+3 → evol x s 0 = true) :
    Reset (evol x t) := by
  have one (u : Nat) (lo : t ≤ u) (hi : u ≤ t+2) : evol x u (-1) = false := by
    rw [show (-1:Int) = 0-1 by decide, west, h u lo (by omega), h (u+1) (by omega) (by omega)]
    rfl
  have two (u : Nat) (lo : t ≤ u) (hi : u ≤ t+1) : evol x u (-2) = true := by
    rw [show (-2:Int) = -1-1 by decide, west, one u lo (by omega),
      one (u+1) (by omega) (by omega), show (-1:Int)+1 = 0 by decide, h u lo (by omega)]
    rfl
  refine ⟨-3, ?_, Or.inl ⟨by rw [show (-3:Int)+1 = -2 by decide]; exact two t (by omega) (by omega), by rw [show (-3:Int)+2 = -1 by decide]; exact one t (by omega) (by omega)⟩⟩
  rw [show (-3:Int) = -2-1 by decide, west, two t (by omega) (by omega),
    two (t+1) (by omega) (by omega)]
  rfl

/-- Look back n steps from the arrival at +1. The first black west of the gap
is at −n−1 and its western neighbor flips at each step. -/
theorem approach {a : Nat} (off : ∀ t, t ≤ a+2 → evol x t 0 = false)
    (early : ∀ t, t < a → evol x t 1 = false) (hit : evol x a 1 = true) :
    ∀ n, n ≤ a →
      (∀ i : Int, -(n:Int) ≤ i → i ≤ 0 → evol x (a-n) i = false) ∧
      evol x (a-n) (-(n:Int)-1) = true ∧
      evol x (a-n) (-(n:Int)-2) = decide (n%2 = 1) := by
  intro n
  induction n with
  | zero =>
    intro _
    have one : evol x a (-1) = true := by
      rw [show (-1:Int) = 0-1 by decide, west, off (a+1) (by omega), Int.zero_add, hit]
      simp
    have next : evol x (a+1) 1 = true := by
      rw [evol, hit,show (1:Int)-1=0 by decide, off a (by omega)]
      rfl
    have second : evol x (a+1) (-1) = true := by
      rw [show (-1:Int) = 0-1 by decide, west, off (a+1+1) (by omega), Int.zero_add, next]
      simp
    rw [Nat.sub_zero,show -((0:Nat):Int)=0 by decide]
    refine ⟨fun i b c => by rw [show i=0 by omega]; exact off a (by omega),one,?_⟩
    rw [show (0:Int)-2 = -1-1 by decide, west, one, second]
    rfl
  | succ n ih =>
    intro le
    obtain ⟨clear,tip,tail⟩ := ih (by omega)
    let t := a-(n+1)
    have step : t+1=a-n := by unfold t;omega
    have blank (k : Nat) (hk : k ≤ n+1) :
        evol x t (-(k:Int)) = false ∧ evol x t (-(k:Int)+1) = false := by
      induction k with
      | zero => exact ⟨off t (by omega),early t (by omega)⟩
      | succ k prev =>
        obtain ⟨b,c⟩ := prev (by omega)
        rw [show -((k+1:Nat):Int) = -(k:Int)-1 by omega, Int.sub_add_cancel]
        refine ⟨?_,b⟩
        rw [west,step,b,c,clear _ (by omega) (by omega)]
        rfl
    obtain ⟨b,c⟩ := blank (n+1) (by omega)
    have first : evol x t (-((n+1:Nat):Int)-1) = true := by
      rw [west,step,b,c,show -((n+1:Nat):Int) = -(n:Int)-1 by omega,tip]
      rfl
    refine ⟨fun i lo hi => ?_, first, ?_⟩
    · have w := (blank (-i).toNat (by omega)).1
      rwa [show -((-i).toNat:Int)=i by omega] at w
    · change evol x t _ = _
      rw [show -((n+1:Nat):Int)-2 = -((n+1:Nat):Int)-1-1 by omega,
        west,step,first,show -((n+1:Nat):Int)-1 = -(n:Int)-2 by omega,tail]
      by_cases p : n%2 = 1
      · rw [decide_eq_true p,decide_eq_false (show ¬ (n+1)%2=1 by omega)];rfl
      rw [decide_eq_false p,decide_eq_true (show (n+1)%2=1 by omega)];rfl

/-- A dry front at age at least six has one of two ten-cell words. An odd
number of further free steps puts it in a four-word set. -/
def oddFront : List Nat := [19,275,531,787]
theorem front_start : ages.all (fun c =>
    let z := iterQ 10 2 c
    look z 10 || decide (Q 10 z ∈ oddFront)) = true := by decide +kernel
theorem front_closed : oddFront.all (fun c => decide (Q 10 (Q 10 c) ∈ oddFront)) = true :=
  by decide +kernel
theorem front_finish : oddFront.all (fun c =>
    [2,3,4].all (fun j => look (clamp c j) (10-j))) = true := by decide +kernel

theorem odd_steps {z s a : Nat} (odd : z%2=1) (old : 6 ≤ s) (le : s ≤ a)
    (par : (a-s)%2=1) (dry : look (iterQ 10 s z) 10 ≠ true) :
    iterQ 10 a z ∈ oddFront := by
  have start : iterQ 10 (s+1) z ∈ oddFront := by
    have k := List.all_eq_true.mp front_start _ (aged z (s-2) odd (by omega))
    rw [← iterQ_add, show s-2+2=s by omega, Bool.or_eq_true] at k
    exact of_decide_eq_true (k.resolve_left dry)
  have loop (k : Nat) : iterQ 10 (s+1+2*k) z ∈ oddFront := by
    induction k with
    | zero => exact start
    | succ k ih =>
      rw [show s+1+2*(k+1) = s+1+2*k+1+1 by omega,iterQ,iterQ]
      exact of_decide_eq_true (List.all_eq_true.mp front_closed _ ih)
  exact (show a=s+1+2*((a-s)/2) by omega) ▸ loop ((a-s)/2)

theorem even_reset {a s : Nat} (off : ∀ t, t ≤ a+2 → evol x t 0 = false)
    (early : ∀ t, t < a → evol x t 1 = false) (hit : evol x a 1 = true)
    (le : s ≤ a) (even : (a-s)%2 = 0) : Reset (evol x s) := by
  obtain ⟨z,b,p⟩ := approach off early hit (a-s) (by omega)
  rw [show a-(a-s)=s by omega] at z b p
  rw [decide_eq_false (show ¬ (a-s)%2=1 by omega)] at p
  refine ⟨_,p,Or.inl ⟨?_,?_⟩⟩
  · rwa [show -((a-s:Nat):Int)-2+1 = -((a-s:Nat):Int)-1 by omega]
  exact z _ (by omega) (by omega)

/-- Inside any white episode, all dates without a reset from offset 6 on
fit in three consecutive rows. -/
theorem white_window {a s r : Nat} (hit : x ((a+1:Nat):Int) = true)
    (first : ∀ i : Int, 0 < i → i < ((a+1:Nat):Int) → x i = false)
    (off : ∀ t, t ≤ r → evol x t 0 = false)
    (old : 6 ≤ s) (gap : s+3 ≤ r) (dry : ¬ Reset (evol x s)) : Reset (evol x r) := by
  have arrival (ar : a ≤ r) : evol x a 1 = true := by
    have w := arrive (x:=x) (b:=a+1) (by omega) hit first (fun t lt => off _ (by omega))
    rwa [show a+1-1=a by omega] at w
  by_cases h : a ≤ s
  · have stay := Rule30FiniteBlackRuns.black_stays x 0 a (s-a)
      (fun t ht => off _ (by omega)) (arrival (by omega)) (s-a) (by omega)
    rw [show a+(s-a)=s by omega] at stay
    have w := even_reset (x:=evol x s) (s:=0) (a:=0)
      (fun t ht => by rw [evol_add]; exact off _ (by omega)) (fun t ht => by omega)
      stay (by omega) (by omega)
    exact (dry w).elim
  by_cases band : a+2 ≤ r ∧ r ≤ a+4
  case neg => exact white_resets hit first off (by omega)
  have same (t : Nat) (le : t ≤ a) := cut_agrees first (t:=t)
    (fun k hk => off k (by omega)) (by omega)
  have early (t : Nat) (lt : t < a) : evol x t 1 = false := by
    rw [same t (by omega) _ (by decide)]
    exact evol_left_zero _ _ (cut_off x (a+1)) _ _ (by omega)
  have par : (a-s)%2=1 := by
    apply Classical.byContradiction; intro q
    exact dry (even_reset (fun t ht => off t (by omega)) early (arrival (by omega)) (by omega) (by omega))
  let z := packCollar (cut x (a+1)) ((a+1:Nat):Int) 10
  have odd : z % 2 = 1 := by
    have bit := (packed (cut x (a+1)) ((a+1:Nat):Int) 10).2 0 (by decide)
    have edge : cut x (a+1) (a+1:Nat) = true := by simp only [cut,ite_eq_right (Int.lt_irrefl _),hit]
    simpa only [Nat.testBit_zero, Int.ofNat_zero, Int.add_zero, edge,z,decide_eq_true_eq] using bit
  have bits (t j:Nat) (hj:j<10) : (iterQ 10 t z).testBit j = evol (cut x (a+1)) t (((a+1:Nat):Int)-t+j) := by
    unfold z
    rw [← packCollar_evol_eq_iterQ _ _ (cut_off x (a+1))]
    exact (packed _ _ 10).2 j hj
  have miss : look (iterQ 10 s z) 10 ≠ true := by
    intro found
    refine dry (look_reset (q:=((a+1:Nat):Int)-s) (fun j hj => ?_) ?_ found)
    · rw [bits s j hj, same s (by omega) _ (by omega)]
    rw [same s (by omega) _ (by omega)]
    exact evol_left_zero _ _ (cut_off x (a+1)) _ _ (by omega)
  have mem := odd_steps odd old (by omega) par miss
  have ready := List.all_eq_true.mp (List.all_eq_true.mp front_finish _ mem) (r-a)
    (by simp;omega)
  have cc : ∀ j, j < 10 → (iterQ 10 a z).testBit j = evol x a (1+(j:Int)) := by
    intro j hj
    rw [bits a j hj,same a (by omega) _ (by omega)]
    congr 1;omega
  have row := clamp_agrees cc (r:=r-a) (fun k hk => off _ (by omega))
  rw [show a+(r-a)=r by omega] at row
  exact look_reset (q:=1) (fun j hj => row _ (by omega)) (off r (by omega)) ready

theorem earliest (p : Nat → Prop) (n : Nat) (hn : p n) :
    ∃ s, s ≤ n ∧ p s ∧ ∀ j, j < s → ¬ p j := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases q : ∃ j, j < n ∧ p j
    · obtain ⟨j,l,h⟩ := q
      obtain ⟨s,t,h,w⟩ := ih j l h
      exact ⟨s,by omega,h,w⟩
    exact ⟨n,by omega,hn,fun j l h => q ⟨j,l,h⟩⟩

private theorem free {y : Int → Bool} {u v : Nat} (le : u ≤ v)
    (res : ∀ t, u < t → t ≤ v → Reset (evol y t)) : Cost y 0 u v := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  exact Cost.resets d res

section
variable {y : Int → Bool} {h q : Nat} (black : evol y h = fun _ => true)
  (base : Period (evol y (h-1)) 3)
include black base

private theorem short {u v : Nat} (le : u ≤ v) (len : v ≤ u+3)
    (fit : v+10 ≤ h) : Cost y 1 u v := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  exact Cost.three black base (by omega) fit

theorem white_tail (pos : 0 < q) (per : Period y q)
    {b u v : Nat} (old : b+5 ≤ u) (le : u ≤ v) (fit : v+10 ≤ h)
    (off : ∀ t, b ≤ t → t ≤ v → evol y t 0 = false) : Cost y 1 u v := by
  obtain ⟨m,hm,_,hit,first⟩ := first_east pos (evol_shift_all per b)
    (has_black (reaches black (s:=b) (by omega))) (off b (by omega) (by omega))
  obtain ⟨a,rfl⟩ : ∃ a, m = a+1 := ⟨m-1,by omega⟩
  let p := fun t => u < t ∧ ¬ Reset (evol y t)
  by_cases d : ∃ t, t ≤ v ∧ p t
  case neg =>
    have pre : Cost y 0 u v := free le (fun t l r => Classical.byContradiction
      (fun dry => d ⟨t,r,l,dry⟩))
    exact pre.trans (short black base (by omega) (by omega) fit)
  obtain ⟨n,hi,dry⟩ := d
  obtain ⟨s,ls,⟨lo,dry⟩,before⟩ := earliest p n dry
  let w := min v (s+2)
  have pre : Cost y 0 u (s-1) := free (by omega) (fun t l r => Classical.byContradiction
    (fun dry => before t (by omega) ⟨l,dry⟩))
  have post : Cost y 0 w v := by
    apply free (by omega)
    intro r l hi
    have eq (t : Nat) (ht : b ≤ t) : evol (evol y b) (t-b) = evol y t := by
      rw [evol_add,show b+(t-b)=t by omega]
    rw [←eq s (by omega)] at dry
    rw [←eq r (by omega)]
    exact white_window hit first (fun t lt => by rw [evol_add];exact off _ (by omega) (by omega))
      (by omega) (by omega) dry
  exact (pre.trans (short black base (v:=w) (by omega) (by omega) (by omega))).trans post

omit black base in
private theorem black_start {u b : Nat}
    (on : ∀ t, u < t → t ≤ b → evol y t 0 = true) : Cost y 0 u (max u (b-3)) := by
  exact free (by omega) (fun t l r => black_four t (fun s lt ht => on _ (by omega) (by omega)))

/-- A black interval followed by a white interval, allowing either to be empty. -/
theorem block (pos : 0 < q) (per : Period y q) {u b v : Nat}
    (lo : u ≤ b) (hi : b ≤ v) (fit : v+10 ≤ h)
    (on : ∀ t, u < t → t ≤ b → evol y t 0 = true)
    (off : ∀ t, b < t → t ≤ v → evol y t 0 = false) : Cost y 3 u v := by
  let l := max u (b-3)
  let r := min v (b+6)
  have mid : Cost y 2 l r := by
    have c := Cost.nine black base (d:=r-l) (u:=l) (by omega) (by omega)
    rwa [show l+(r-l)=r by omega] at c
  have tail : Cost y 1 r v := by
    by_cases e : r=v
    · exact short black base (by omega) (by omega) fit
    exact white_tail black base pos per (b:=b+1) (by omega) (by omega) fit off
  exact ((black_start on).trans mid).trans tail
end

private theorem last_run (f : Nat → Bool) (c : Nat) :
    (∀ s, s ≤ c → f s = f c) ∨
    ∃ u, u < c ∧ f u ≠ f c ∧ ∀ s, u < s → s ≤ c → f s = f c := by
  induction c with
  | zero => exact Or.inl (fun s l => by rw [show s=0 by omega])
  | succ c ih =>
    by_cases e : f c = f (c+1)
    · rcases ih with k | ⟨u,h,n,k⟩
      · left; intro s l
        by_cases j : s=c+1
        · rw [j]
        exact (k s (by omega)).trans e
      · refine Or.inr ⟨u,by omega,by rwa [←e],?_⟩
        intro s l r
        by_cases j : s=c+1
        · rw [j]
        exact (k s l (by omega)).trans e
    exact Or.inr ⟨c,by omega,e,fun s l r => by rw [show s=c+1 by omega]⟩

/-- Count two changes per complete black/white pair. A terminal black
run only needs one doubling and can be paid for by a single change. -/
theorem budget {y : Int → Bool} {h q : Nat} (black : evol y h = fun _ => true)
    (base : Period (evol y (h-1)) 3) {g : Nat → Bool} (cover : Covers (trace y) g h)
    (pos : 0 < q) (per : Period y q) :
    ∀ c, c+10 ≤ h → ∃ e, 2*e ≤ 3*visits g c + 6 ∧ Cost y e 0 c := by
  have debit {u c : Nat} (lt : u < c) (fit : c+10 ≤ h) (ne : trace y u ≠ trace y c)
      (run : ∀ s, u < s → s ≤ c → trace y s = trace y c) :
      visits g u + 1 ≤ visits g c := by
    have gu : g u = true := by
      cases e : g u
      · exact (ne ((cover u (by omega) e).trans (run _ (by omega) lt))).elim
      · rfl
    have step := visits_step g u
    rw [gu,ite_eq_left rfl] at step
    exact step ▸ visits_mono g (show u+1 ≤ c by omega)
  intro c
  induction c using Nat.strongRecOn with
  | _ c ih =>
    intro fit
    have blk := fun {u b} lo hi => @block y h q black base pos per u b c lo hi fit
    by_cases col : trace y c = true
    · have one (u : Nat) (lo : u ≤ c)
          (on : ∀ t, u < t → t ≤ c → trace y t = trace y c) : Cost y 1 u c := by
        have pre := black_start (fun t l r => (on t l r).trans col)
        exact pre.trans (short black base (by omega) (by omega) fit)
      rcases last_run (trace y) c with k | ⟨u,l,n,r⟩
      · exact ⟨1,by omega,one 0 (by omega) (fun t _ hi => k t hi)⟩
      obtain ⟨e,he,pre⟩ := ih u l (by omega)
      have d := debit l fit n r
      exact ⟨e+1,by omega,pre.trans (one u (by omega) r)⟩
    have wh : trace y c = false := by cases t : trace y c <;> simp_all
    rcases last_run (trace y) c with k | ⟨b,l,n,r⟩
    · exact ⟨3,by omega,blk (u:=0) (b:=0) (by omega) (by omega) (fun t a d => by omega)
        (fun t _ d => (k t d).trans wh)⟩
    have on : trace y b = true := by rw [wh] at n; cases t : trace y b <;> simp_all
    have off := fun t a d => (r t a d).trans wh
    rcases last_run (trace y) b with k | ⟨u,m,n',r'⟩
    · exact ⟨3,by omega,blk (u:=0) (b:=b) (by omega) (by omega) (fun t _ d => (k t d).trans on) off⟩
    obtain ⟨e,he,pre⟩ := ih u (by omega) (by omega)
    have d := debit l fit n r
    have d' := debit m (by omega) n' r'
    exact ⟨e+3,by omega,pre.trans (blk (u:=u) (b:=b) (by omega) (by omega)
      (fun t a d => (r' t a d).trans on) off)⟩

end SlabBudget

/-- Period cap for a lifted ancestor with k marked comparisons. -/
def modulus (k : Nat) := 96 * 2 ^ ((3*k+6)/2)
def horizon (k : Nat) := (k+1) * (10 * modulus k + 30)
def radius (k : Nat) := 2 * modulus k * horizon k + 4 * modulus k

theorem modulus_min (k : Nat) : 96 ≤ modulus k :=
  Nat.le_mul_of_pos_right 96 (Nat.two_pow_pos _)

/-- The price of `n` changes. -/
def rho (n : Nat) : Nat := (n+1) * 2 ^ (3*n+25)

theorem rho_mono {m n : Nat} (h : m ≤ n) : rho m ≤ rho n :=
  Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))

theorem rho_step (n : Nat) : 8 * rho n ≤ rho (n+1) := by
  unfold rho
  rw [show 3*(n+1)+25 = 3+(3*n+25) by omega, Nat.pow_add 2 3, Nat.mul_left_comm]
  exact Nat.mul_le_mul (by omega) (Nat.le_refl _)

/-- The exponent 25 allows seven bits for each factor of 96,
five for the factor 22 and six for the additive cost. -/
theorem radius_rho (k : Nat) : radius k ≤ rho k := by
  let D := modulus k
  let a := 7+(3*k+6)/2
  have cap : D ≤ 2^a := by
    unfold a
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ (by decide : 96 ≤ 2^7)
  have pad : horizon k + 2 ≤ (k+1)*(11*D) := by
    have low : 96 ≤ D := modulus_min k
    have room := Nat.mul_le_mul_left (k+1) (show 10*D+30+2 ≤ 11*D by omega)
    rw [Nat.mul_add] at room
    change (k+1)*(10*D+30)+2 ≤ _
    omega
  calc
    radius k = 2*D*(horizon k+2) := by
      rw [Nat.mul_add]; unfold radius D; omega
    _ ≤ 2*D*((k+1)*(11*D)) := Nat.mul_le_mul_left _ pad
    _ = (k+1)*(22*(D*D)) := by
      rw [show 22=2*11 by decide]
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ ≤ (k+1)*(2^5*(2^a*2^a)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (by decide) (Nat.mul_le_mul cap cap))
    _ ≤ rho k := by
      rw [← Nat.pow_add, ← Nat.pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by unfold a; omega))

theorem horizon_rho (j : Nat) : horizon j ≤ rho j :=
  Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_left (horizon j)
    (show 0 < 2*modulus j by have := modulus_min j; omega))
    (Nat.le_add_right _ _)) (radius_rho j)

private theorem rho_big (n : Nat) : 1000 ≤ rho n :=
  Nat.le_trans (by decide : 1000 ≤ rho 0) (rho_mono (Nat.zero_le n))

open Rule30MarkedPeriods (last_period visits_suffix lift_black lift_mixed has_white)
open Rule30EpisodeDoublings (last_rows inherit_cover quiet)

set_option maxHeartbeats 1000000
variable {x : Int → Bool} {s M k P T R : Nat}

/-- Renew the period bound after each lift, counting just the marks in
the suffix that the lifted row actually sees. -/
private theorem renew {h q : Nat} {g : Nat → Bool}
    (cov : Covers (trace x) g h) (few : visits g h ≤ k)
    (black : evol x h = fun _ => true) (hq : 0 < q) (per : Period x q) (pos : 0 < h) :
    ∃ p, 0 < p ∧ p ≤ modulus k ∧ Period x p := by
  have base := last_period pos black
  by_cases short : h ≤ 10
  · have a := last_rows black base (h-1) (by omega)
    rw [Nat.sub_self] at a
    refine ⟨_, Nat.mul_pos (by decide) (Nat.two_pow_pos _), ?_, a⟩
    have := Nat.pow_le_pow_right (n:=2) (by decide) (show (h-1+1)/2 ≤ 5 by omega)
    have := Nat.two_pow_pos ((3*k+6)/2)
    unfold modulus
    omega
  obtain ⟨e,le,cost⟩ := SlabBudget.budget black base cov hq per (h-10) (by omega)
  have rows := last_rows black base 9 (by omega)
  rw [show h-1-9 = h-10 by omega] at rows
  have pay := cost _ (by decide) rows
  have := visits_mono g (show h-10 ≤ h by omega)
  refine ⟨_, Nat.mul_pos (Nat.two_pow_pos e) (by decide), ?_, pay⟩
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left 96 (Nat.pow_le_pow_right (by decide) (by omega))

/-- At depth h the remaining width is 2D(H-h)+4D. The invariant includes
a period at most D, even when the most recent lift doubled a period. -/
private theorem bounded_lift {g : Nat → Bool}
    (cov : Covers (trace x) g (horizon k)) (few : visits g (horizon k) ≤ k)
    (slab : ∀ i : Int, 0 ≤ i → i ≤ (radius k:Int) → evol x (horizon k) i = true)
    (h : Nat) (fit : h ≤ horizon k) :
    ∃ y p, 0 < p ∧ p ≤ modulus k ∧ Period y p ∧ evol y h = (fun _ => true) ∧
      (∀ i : Int, 0 ≤ i → i + 2*(modulus k:Int)*h ≤ (radius k:Int) →
        evol x (horizon k-h) i = y i) ∧
      ∀ u, u < h → trace x (horizon k-h+u) = trace y u := by
  have low := modulus_min k
  induction h with
  | zero =>
    refine ⟨fun _ => true,1,by decide,by omega,fun _ => rfl,rfl,?_,by simp⟩
    simpa using slab
  | succ h ih =>
    obtain ⟨y,p,hp,cap,per,out,agree,past⟩ := ih (by omega)
    let a := horizon k - (h+1)
    let r := (radius k:Int) - 2*(modulus k:Int)*h
    have room : 4*(modulus k:Int) ≤ r := by
      have := Nat.mul_le_mul_left (2*modulus k) (show h ≤ horizon k by omega)
      unfold r radius
      have cv (n : Nat) : ((2*modulus k*n : Nat):Int) = 2*(modulus k:Int)*n := by
        rw [Int.natCast_mul, Int.natCast_mul]; rfl
      have t : ((2*modulus k*h:Nat):Int) ≤ ((2*modulus k*horizon k:Nat):Int) := by omega
      rw [cv, cv] at t
      rw [Int.natCast_add, cv, Int.natCast_mul, show ((4:Nat):Int) = 4 by rfl]
      omega
    have now (i : Int) (l : 0 ≤ i) (u : i ≤ r) : evol (evol x a) 1 i = y i := by
      rw [evol_add,show a+1 = horizon k-h by unfold a; omega]
      exact agree i l (by unfold r at u; omega)
    have next : ∃ z q, 0 < q ∧ Period z q ∧ evol z 1 = y ∧
        ∀ i : Int, 0 ≤ i → i ≤ r-2*(modulus k:Int) → evol x a i = z i := by
      by_cases zer : h = 0
      · subst h
        change y = (fun _ => true) at out
        obtain ⟨z,hz,one,eq⟩ := lift_black (evol x a) (r:=r) (by omega)
          (fun i l u => by rw [now i l u, out])
        exact ⟨z,3,by decide,hz,one.trans out.symm,fun i l u => eq i l (by omega)⟩
      obtain ⟨z,hz,one,eq⟩ := lift_mixed _ _ hp (by omega : 4*(p:Int) ≤ r)
        per (has_white (by omega) out) now
      exact ⟨z,2*p,by omega,hz,one,fun i l u => eq i l (by omega)⟩
    obtain ⟨z,q,hq,hz,one,eq⟩ := next
    have finish : evol z (h+1) = fun _ => true := by
      rw [Nat.add_comm, ← evol_add, one, out]
    have hist : ∀ u, u < h+1 → trace x (a+u) = trace z u := by
      rintro (_ | u) hu
      · exact eq 0 (by decide) (by omega)
      · rw [show a+(u+1) = horizon k-h+u by unfold a; omega, past u (by omega)]
        unfold trace
        rw [show u+1=1+u by omega, ← evol_add z 1 u, one]
    have sub := inherit_cover (g:=g) (f:=trace x)
      (by rwa [show a+(h+1) = horizon k by unfold a; omega]) hist
    have mass := visits_suffix g (fun u => g (a+u)) a (h+1) (fun _ _ => rfl)
    rw [show a+(h+1) = horizon k by unfold a; omega] at mass
    obtain ⟨n,hn,bound,pn⟩ := renew sub (Nat.le_trans mass few) finish hq hz (by omega)
    refine ⟨z,n,hn,bound,pn,finish,?_,hist⟩
    intro i l u
    apply eq i l
    simp only [Int.natCast_succ, Int.mul_add, Int.mul_one] at u
    unfold r
    omega

/-- Each of the k+1 disjoint blocks of length 10D+30 needs a mark. -/
theorem slab_history (x : Int → Bool) (k : Nat) (g : Nat → Bool)
    (cov : Covers (trace x) g (horizon k))
    (slab : ∀ i : Int, 0 ≤ i → i ≤ (radius k:Int) → evol x (horizon k) i = true) :
    k < visits g (horizon k) := by
  apply Nat.lt_of_not_ge
  intro few
  obtain ⟨y,p,hp,le,per,out,_,hist⟩ := bounded_lift cov few slab _ (Nat.le_refl _)
  simp only [Nat.sub_self, Nat.zero_add] at hist
  let L := 10*modulus k+30
  have strict (a : Nat) (fit : a+L ≤ horizon k) : visits g a < visits g (a+L) := by
    apply Nat.lt_of_not_ge
    intro bad
    have same := quiet cov fit (fun u lt => Rule30MarkedPeriods.visits_clear g bad (a+u)
      (by omega) (by omega))
    have lim := Rule30MarkedPeriods.constant_bound (x:=evol y a) (L:=L)
      (b:=trace x a) hp (evol_shift_all per _) (by omega : L ≤ horizon k-a)
      (Rule30MarkedPeriods.reaches out (by omega)) (fun u lt => by
        rw [evol_add, ← same u lt]; exact (hist _ (by omega)).symm)
    unfold L at lim
    omega
  have count (n : Nat) (hn : n ≤ k+1) : n ≤ visits g (n*L) := by
    induction n with
    | zero => omega
    | succ n ih =>
      have step := Nat.mul_le_mul_right L hn
      rw [Nat.succ_mul] at step ⊢
      exact Nat.lt_of_le_of_lt (ih (by omega)) (strict _ step)
  exact Nat.not_succ_le_self _ (Nat.le_trans (count (k+1) (by omega)) few)

/-- Count only comparisons strictly before the black row, omitting the
transition into that row. No spatial or temporal periodicity is assumed. -/
theorem before_black {t : Nat} (old : horizon k ≤ t)
    (slab : ∀ j : Int, 0 ≤ j → j ≤ (radius k:Int) → evol x t j = true) :
    k < flips (col x) (t-horizon k) (horizon k-1) := by
  let a := t-horizon k
  let f := fun s => change (col x) (a+s)
  let marks := fun s => if s+1 < horizon k then f s else false
  have id (u : Nat) : trace (evol x a) u = col x (a+u) := by
    unfold trace; rw [evol_add]; rfl
  have cover : Covers (trace (evol x a)) marks (horizon k) := by
    intro u fit clear
    rw [id,id,← Nat.add_assoc]
    apply same_of_no_change
    simpa only [marks,ite_eq_left fit] using clear
  have many := slab_history (evol x a) k marks cover (by
    rw [evol_add,show a+horizon k=t by dsimp [a];omega]; exact slab)
  have pos : 0 < horizon k := by unfold horizon;exact Nat.mul_pos (by omega) (by omega)
  have same (n : Nat) (lt : n < horizon k) : visits marks n = visits f n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [visits_step,visits_step,ih (by omega),show marks n=f n from ite_eq_left lt]
  have eq := visits_step marks (horizon k-1)
  rw [show horizon k-1+1=horizon k by omega,same (horizon k-1) (by omega),
    show marks (horizon k-1)=false from ite_eq_right (by omega)] at eq
  rw [eq] at many
  exact many

/-- An all-black interval clears its forward triangle. -/
theorem triangle (first : ∀ j : Int, -(M:Int) ≤ j → j ≤ (M:Int) → evol x s j = true) :
    ∀ t, 0 < t → t ≤ M → ∀ j : Int, -(M:Int)+t ≤ j → j+t ≤ (M:Int) →
      evol x (s+t) j = false := by
  intro t
  induction t with
  | zero => omega
  | succ t ih =>
    intro _ ht j l r
    rw [← Nat.add_assoc,evol]
    by_cases z : t=0
    · subst t
      simp only [Nat.add_zero]
      rw [first _ (by omega) (by omega),first _ (by omega) (by omega),first _ (by omega) (by omega)]
      rfl
    rw [ih (by omega) (by omega) _ (by omega) (by omega),ih (by omega) (by omega) _ (by omega) (by omega),
      ih (by omega) (by omega) _ (by omega) (by omega)] <;> first | rfl | omega

private theorem limit (f : Nat → Bool) (a n : Nat) : flips f a n ≤ n := by
  induction n with
  | zero => simp [flips]
  | succ n ih =>
    rw [flips_succ]
    cases change f (a+n) <;> simp <;> omega

/-- Two physical appearances. The second need only cover the eastern
side. Neither endpoint transition is counted. -/
theorem two_returns (hp : 0 < P) (size : radius k ≤ M)
    (first : ∀ j : Int, -(M:Int) ≤ j → j ≤ (M:Int) → evol x s j = true)
    (last : ∀ j : Int, 0 ≤ j → j ≤ (radius k:Int) → evol x (s+P) j = true) :
    k < flips (col x) (s+1) (P-2) ∧ M+k+2 ≤ P := by
  have white (t : Nat) (l : 0 < t) (r : t ≤ M) : col x (s+t) = false :=
    triangle first t l r 0 (by omega) (by omega)
  have gap : M < P := by
    apply Nat.lt_of_not_ge
    intro hm
    have h := last 0 (by omega) (by omega)
    rw [show evol x (s+P) 0=col x (s+P) from rfl,white P hp hm] at h
    contradiction
  have pos : 0 < horizon k := by unfold horizon;exact Nat.mul_pos (by omega) (by omega)
  have small : horizon k ≤ M := by
    have m := modulus_min k
    have : horizon k ≤ 2*modulus k*horizon k := Nat.le_mul_of_pos_left _ (by omega)
    unfold radius at size;omega
  have many := before_black (t:=s+P) (k:=k) (by omega) last
  have count := flips_append (col x) (s+1) (P-horizon k-1) (horizon k-1)
  rw [show s+1+(P-horizon k-1)=s+P-horizon k by omega,
    show P-horizon k-1+(horizon k-1)=P-2 by omega] at count
  have initial (n : Nat) (hn : n+1 ≤ M) : flips (col x) (s+1) n = 0 := by
    induction n with
    | zero => simp [flips]
    | succ n ih =>
      rw [flips_succ,ih (by omega),change,show s+1+n=s+(1+n) by omega,
        show s+(1+n)+1=s+(1+n+1) by omega,white _ (by omega) (by omega),
        white _ (by omega) (by omega)]
      rfl
  have cut := flips_append (col x) (s+1) (M-1) (P-M-1)
  rw [initial (M-1) (by omega),show M-1+(P-M-1)=P-2 by omega] at cut
  have cap := limit (col x) (s+1+(M-1)) (P-M-1)
  omega

/-- A direct spacing bound using just the two radii. -/
theorem spacing (hp : 0 < P) (size : (k+1)*2^(3*k+25) ≤ M)
    (first : ∀ j : Int, -(M:Int) ≤ j → j ≤ (M:Int) → evol x s j = true)
    (last : ∀ j : Int, 0 ≤ j → j ≤ (M:Int) → evol x (s+P) j = true) :
    M+k+2 ≤ P := by
  have enough : radius k ≤ M := Nat.le_trans (radius_rho k) size
  exact (two_returns hp enough first (fun j l h => last j l (by omega))).2

/-! ### Paying for the preceding run

Use the period walk of Rule30ColumnPeriods in extremal form. Choose the
earliest affordable stop before a masked mismatch v. At the start b of
the preceding run, use the least j whose preceding window of length rho j
contains at most j changes. That window supplies the white witness at
both phases. Minimality supplies j changes in a shorter window.
-/

open Rule30ColumnPeriods (first_change prev_change diff_of_change black_limit cone_agree col_shift)
open Rule30ColumnPeriods.Capture (tail_and_stripe)
open Rule30Prize (center)

private theorem split_count (f : Nat → Bool) {a b c : Nat} (ab : a ≤ b) (bc : b ≤ c) :
    flips f a (c-a) = flips f a (b-a) + flips f b (c-b) := by
  rw [← show b-a+(c-b) = c-a by omega, flips_append, show a+(b-a)=b by omega]

private theorem repeat_count {f : Nat → Bool} (per : ∀ t, T ≤ t → f (t+P) = f t)
    {a : Nat} (late : T ≤ a) (n : Nat) : flips f (a+P) n = flips f a n := by
  have h := flips_append f a P n
  rw [Nat.add_comm P n, flips_append, flips_period per a late, flips_period per (a+n) (by omega)] at h
  omega

private theorem white_near {t j : Nat} (old : rho j ≤ t)
    (on : col x t = true) (few : flips (col x) (t-rho j) (rho j) ≤ j) :
    ∃ i : Nat, 1 ≤ i ∧ i ≤ rho j ∧ evol x t i = false := by
  have h := horizon_rho j
  have r := radius_rho j
  apply Classical.byContradiction
  intro none
  have many := before_black (k:=j) (x:=x) (t:=t) (by omega) (by
    intro i lo hi
    by_cases z : i = 0
    · subst i; exact on
    cases no : evol x t i with
    | true => rfl
    | false =>
      exact (none ⟨i.toNat, by omega, by omega, by rwa [Int.toNat_of_nonneg lo]⟩).elim)
  have cut := split_count (col x) (a:=t-rho j) (b:=t-horizon j) (c:=t) (by omega) (by omega)
  rw [show t-(t-rho j)=rho j by omega, show t-(t-horizon j)=horizon j by omega] at cut
  have := flips_mono (col x) (t-horizon j) (show horizon j-1 ≤ horizon j by omega)
  omega

/-- One bound for either color. In the white case both phases generate
the same stripe, long enough to reach the mismatch if the run is too long. -/
private theorem run_length {b v j : Nat}
    (per : ∀ t, T ≤ t → col x (t+P) = col x t)
    (diff : evol x v 1 ≠ evol x (v-P) 1) (wv : col x v = false)
    (late : T + P + rho j ≤ b) (bs : b < s) (sv : s ≤ v)
    (edge : change (col x) b = true)
    (flat : ∀ u, b < u → u ≤ s → col x u = col x s)
    (stop : s = v ∨ change (col x) s = true)
    (few : flips (col x) (b-rho j) (rho j) ≤ j) :
    s-b ≤ rho j + 5*(v-s) + 10 := by
  cases bit : col x s with
  | true =>
    have last : col x (s+1) = false := by
      rcases stop with rfl | hs
      · rw [wv] at bit; exact absurd bit (by decide)
      exact Bool.eq_false_iff.mpr (fun on => diff_of_change hs (bit.trans on.symm))
    have lt : s < v := by
      by_cases eq : s = v
      · rw [eq, wv] at bit; exact absurd bit (by decide)
      omega
    have bound := black_limit (x:=x) per diff (b+1) (s-b) (by omega)
      (fun u lo hi => (flat u (by omega) (by omega)).trans bit)
      (by rw [show b+1+(s-b) = s+1 by omega]; exact last) (by omega)
    omega
  | false =>
    have on : col x b = true := by
      have ne := diff_of_change edge
      rw [flat (b+1) (by omega) (by omega), bit] at ne
      cases h : col x b
      · exact (ne h).elim
      · rfl
    let d := (v-s+1)/2
    apply Nat.le_of_not_gt
    intro long
    have room : rho j + 9*d ≤ s-b-1 := by unfold d; omega
    have stripe (t : Nat) (phase : t = b ∨ t+P = b) :
        ∀ i : Int, 1 ≤ i → i ≤ 2*(d:Int)+1 →
        evol x (t+1+(s-b-1)) i = Rule30ArbitraryWhitePadding.EarlyCases.stripe i := by
      have same (u : Nat) : col x (t+u) = col x (b+u) := by
        rcases phase with rfl | e
        · rfl
        rw [show b+u=t+u+P by omega, per _ (by omega)]
      have on' : col x t = true := (same 0).trans on
      have few' : flips (col x) (t-rho j) (rho j) ≤ j := by
        rcases phase with rfl | e
        · exact few
        rw [← repeat_count per (by omega : T ≤ t-rho j),
          show t-rho j+P=b-rho j by omega]
        exact few
      exact (tail_and_stripe (x:=x) t (rho j) d (s-b-1) on' (white_near (x:=x) (j:=j) (t:=t) (by omega) on' few')
        (fun u hu => by
          rw [Nat.add_assoc]
          exact (same (1+u)).trans ((flat (b+(1+u)) (by omega) (by omega)).trans bit)) room).2
    have east := stripe b (Or.inl rfl)
    have west := stripe (b-P) (Or.inr (by omega))
    rw [show b+1+(s-b-1)=s by omega] at east
    rw [show b-P+1+(s-b-1)=s-P by omega] at west
    apply diff
    have eq := cone_agree (x:=x) s (s-P) (v-s+1)
      (fun u => by
        rw [show s+u=s-P+u+P by omega]
        exact per _ (by omega))
      (fun i l r => (east i l (by unfold d; omega)).trans (west i l (by unfold d; omega)).symm)
      (v-s) 1 (by decide) (by omega)
    rwa [show s+(v-s)=v by omega, show s-P+(v-s)=v-P by omega] at eq

/-- Choose the first window that fits its own change budget. If j is
positive, move to the first change in the preceding, smaller window. -/
private theorem window {b : Nat}
    (per : ∀ t, T ≤ t → col x (t+P) = col x t)
    (few : flips (col x) T P ≤ R) (room : rho R ≤ P) (late : T+P ≤ b)
    (edge : change (col x) b = true) :
    ∃ j e, j ≤ R ∧ flips (col x) (b-rho j) (rho j) ≤ j ∧
      e ≤ b ∧ b-e ≤ rho j ∧ change (col x) e = true ∧ j ≤ flips (col x) e (b-e) := by
  have top := flips_mono (col x) (b-rho R) room
  rw [flips_period per _ (by omega)] at top
  obtain ⟨j,hj,ok,minimal⟩ := SlabBudget.earliest
    (fun j => flips (col x) (b-rho j) (rho j) ≤ j) R (Nat.le_trans top few)
  cases j with
  | zero => exact ⟨0,b,hj,ok,by omega,by omega,edge,by omega⟩
  | succ j =>
    have many := Nat.lt_of_not_ge (minimal j (by omega))
    have m := rho_mono (show j ≤ j+1 by omega)
    have n := rho_mono hj
    obtain ⟨e,l,r,ch,eq⟩ := first_change (col x) (b-rho j) (rho j) (by omega)
    rw [show b-rho j+rho j=b by omega] at eq
    exact ⟨j+1,e,hj,ok,by omega,by omega,ch,by omega⟩

private theorem previous_edge {f : Nat → Bool} (per : ∀ t, T ≤ t → f (t+P) = f t)
    (hp : 0 < P) (mixed : ¬ ∃ a b, ∀ t, a ≤ t → f t = b) (late : T+P ≤ s) :
    ∃ b, s-P ≤ b ∧ b < s ∧ change f b = true ∧ ∀ u, b < u → u ≤ s → f u = f s := by
  have pos : 0 < flips f (s-P) P := by
    rw [flips_period per _ (by omega)]
    apply Nat.pos_of_ne_zero
    intro no
    refine mixed ⟨T,f T,?_⟩
    intro t ht
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ht
    induction n with
    | zero => rfl
    | succ n ih =>
      let t := T+n
      have ht : T ≤ t := by unfold t; omega
      change f (t+1) = f T
      have zero := flips_cons f t (P-1)
      rw [show P-1+1=P by omega, flips_period per t ht, no] at zero
      cases h : change f t with
      | false => exact (same_of_no_change h).symm.trans (ih ht)
      | true => simp [h] at zero; omega
  obtain ⟨a,l,r,c,_⟩ := first_change f (s-P) P pos
  obtain ⟨b,u,w,q,z⟩ := prev_change f a c s (by omega)
  exact ⟨b,by omega,w,q,z⟩

/-- A stop s costs at most four times the price of its changes through
v. Moving left costs at most six times the old distance plus two window
lengths and ten ticks. The extra change at b pays for both terms. -/
private theorem earlier {v : Nat} (hp : 0 < P)
    (per : ∀ t, T ≤ t → col x (t+P) = col x t)
    (few : flips (col x) T P ≤ R) (large : 32*rho R < P)
    (mixed : ¬ ∃ a c, ∀ t, a ≤ t → col x t = c)
    (late : T+5*P ≤ v) (wv : col x v = false) (diff : evol x v 1 ≠ evol x (v-P) 1)
    (sv : s ≤ v) (near : v-s < P) (stop : s = v ∨ change (col x) s = true)
    (ok : v-s ≤ 4*rho (flips (col x) s (v-s))) :
    ∃ e, e < s ∧ change (col x) e = true ∧ v-e < P ∧ v-e ≤ 4*rho (flips (col x) e (v-e)) := by
  obtain ⟨b,lb,bs,edge,flat⟩ := previous_edge (s:=s) per hp mixed (by omega)
  obtain ⟨j,e,jR,paid,eb,short,hit,credit⟩ := window per few (by omega) (by omega) edge
  have jr := rho_mono jR
  have length := run_length per diff wv (by omega) bs sv edge flat stop paid
  have count := flips_mono (col x) s (Nat.le_of_lt near)
  rw [flips_period per s (by omega)] at count
  have cap := rho_mono (Nat.le_trans count few)
  have big := rho_big R
  refine ⟨e,by omega,hit,by omega,?_⟩
  have first := flips_cons (col x) b (s-b-1)
  rw [show s-b-1+1=s-b by omega,edge] at first
  simp only [Bool.toNat_true] at first
  have left := split_count (col x) eb (Nat.le_trans (Nat.le_of_lt bs) sv)
  have right := split_count (col x) (Nat.le_of_lt bs) sv
  have grow {i n : Nat} (lt : i < n) : 8*rho i ≤ rho n :=
    Nat.le_trans (rho_step i) (rho_mono lt)
  have g1 := grow (show flips (col x) s (v-s) < flips (col x) e (v-e) by omega)
  have g2 := grow (show j < flips (col x) e (v-e) by omega)
  have g3 := rho_big j
  omega

private theorem at_zero {lo : Int} (one : x lo = true) (zero : ∀ i, i < lo → x i = false)
    (hp : 0 < P) (per : ∀ t, T ≤ t → col x (t+P) = col x t)
    (few : flips (col x) T P ≤ R) : P ≤ 32*rho R := by
  apply Nat.le_of_not_gt
  intro large
  let n := T+5*P+lo.natAbs
  obtain ⟨v,hv,_,wv,diff⟩ := Rule30FiniteMaskedJen.periodic_window one zero (i:=0)
    hp per n (n-lo).toNat (by unfold n; omega) (by unfold n; omega)
  let valid := fun u => v-u < P ∧ (u = v ∨ change (col x) u = true) ∧
    v-u ≤ 4*rho (flips (col x) u (v-u))
  obtain ⟨a,av,⟨near,stop,ok⟩,least⟩ := SlabBudget.earliest valid v
    ⟨by omega,Or.inl rfl,by omega⟩
  obtain ⟨e,lt,hit,close,good⟩ := earlier hp per few large
    (Rule30FiniteConfigs.no_column_eventually_constant one zero 0)
    (by unfold n at hv; omega : T+5*P ≤ v) wv diff av near stop ok
  exact least e lt ⟨close,Or.inr hit,good⟩

/-- Changes include the comparison across the period seam. -/
theorem period_cap {lo : Int} (one : x lo = true) (zero : ∀ j, j < lo → x j = false)
    (i : Int) (hp : 0 < P) (per : ∀ t, T ≤ t → evol x (t+P) i = evol x t i)
    (few : flips (fun t => evol x t i) T P ≤ R) :
    P ≤ (R+1)*2^(3*R+30) := by
  have eq : (R+1)*2^(3*R+30) = 32*rho R := by
    unfold rho
    rw [show 3*R+30=5+(3*R+25) by omega,Nat.pow_add,Nat.mul_left_comm]
  rw [eq]
  have shift := col_shift x i
  refine at_zero (x:=fun p => x (p+i)) (lo:=lo-i) (T:=T)
    (by simpa using one) (fun p h => zero _ (by omega)) hp ?_ ?_
  · rw [shift]; exact per
  · rw [shift]; exact few

/-- Specialization to the actual one-cell center. -/
theorem singleton (hp : 0 < P) (per : ∀ t, T ≤ t → center (t+P) = center t)
    (few : flips center T P ≤ R) : P ≤ (R+1)*2^(3*R+30) := by
  have eq : (fun t => evol seed t 0) = center := funext (fun t => evol_seed t 0)
  refine period_cap (x:=seed) (lo:=0) (T:=T) (by decide)
    (fun p h => by simp [seed,show p ≠ 0 by omega]) 0 hp ?_ (by rw [eq]; exact few)
  intro t lt
  rw [evol_seed,evol_seed]
  exact per _ lt

/-- No period above the old threshold for the near-full interval argument. -/
theorem exclude (per : ∀ t, T ≤ t → center (t+P) = center t)
    (few : flips center T P ≤ R) (large : 2^(5*R+65) < P) : False := by
  have cap := singleton (Nat.lt_trans (Nat.two_pow_pos _) large) per few
  have f : R+1 ≤ 2^R := by
    clear cap few large
    induction R with
    | zero => decide
    | succ r ih => rw [Nat.pow_succ];omega
  have h := Nat.mul_le_mul_right (2^(3*R+30)) f
  rw [← Nat.pow_add] at h
  exact Nat.not_lt_of_ge (Nat.le_trans cap (Nat.le_trans h
    (Nat.pow_le_pow_right (by decide) (by omega)))) large

/-- The overlap with the earlier near-full interval. Just one such eastern
half at a sufficiently late date contradicts the change budget, even
on an arbitrary initial row without a leftmost black cell. -/
theorem no_near_full {t : Nat} (per : ∀ u, T ≤ u → col x (u+P) = col x u)
    (few : flips (col x) T P ≤ R) (large : 2^(5*R+65) < P) (late : T+P ≤ t)
    (slab : ∀ j : Int, 0 ≤ j → j ≤ ((P - (R+1)*2^(4*R+21) : Nat) : Int) →
      evol x t j = true) : False := by
  have f : R+1 ≤ 2^R := by
    clear few large slab
    induction R with
    | zero => decide
    | succ r ih => rw [Nat.pow_succ]; omega
  have size : rho R + (R+1)*2^(4*R+21) ≤ P := by
    have a := Nat.mul_le_mul_right (2^(3*R+25)) f
    have b := Nat.mul_le_mul_right (2^(4*R+21)) f
    rw [← Nat.pow_add] at a b
    have c : 2^(R+(3*R+25)) ≤ 2^(5*R+64) := Nat.pow_le_pow_right (by decide) (by omega)
    have d : 2^(R+(4*R+21)) ≤ 2^(5*R+64) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [show 5*R+65=5*R+64+1 by omega,Nat.pow_succ] at large
    unfold rho
    omega
  have h := horizon_rho R
  have r := radius_rho R
  have many := before_black (k:=R) (t:=t) (x:=x) (by omega)
    (fun j l hi => slab j l (by omega))
  have lim := flips_mono (col x) (t-horizon R)
    (show horizon R-1 ≤ P by omega)
  rw [flips_period per _ (by omega)] at lim
  omega

end Ruliology.CellularAutomata.Rule30SparseReturns
