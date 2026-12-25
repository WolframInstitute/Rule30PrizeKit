module

public import Ruliology.CellularAutomata.Rule30DrivenLeftComplexity
public import Ruliology.CellularAutomata.Rule30HorizontalVocabulary
public import Ruliology.CellularAutomata.Rule30RootedWhiteReturns
public import Ruliology.CellularAutomata.Rule30VacuumGapAncestry

/-!
The periodic-strip barrier works for every moving left edge of Rule 30,
including the packed integer map with arbitrary injections at its low bit.
Cofinal settled white/black pairs come from the recurrent strip associated
to a late orbit. This does not require the recurrent strip to be unique.
Unlike the singleton cyclic-strip exclusion, this result is for arbitrary
positive packed seeds and arbitrary boundary forcing. Congruent low-bit
residues at distinct ages have an unbounded additive deficit from the
later age plus the initial top-bit index (`driven_residue_deficit`).
By observability the same deficit applies to repeated parity factors
whose intervening driver words agree (`driven_factor_repetition_deficit`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30DrivenEdgeRepetition

open Rule30Jen (rule)
open Rule30AgedLeftDiagonals (PeriodFrom Recurrence period_mul uniform_period)
open Rule30HorizontalVocabulary.ParityBarrier
open Rule30HorizontalVocabulary.BackwardBarrier (Match forward restore)
open Rule30DrivenLeftComplexity
  (drivenL drivenL_band_all_b testBit_drivenL_succ_succ)

open Rule30FiniteDiagonals (Ld Ld_zero_succ Ld_one_succ Ld_step)
open Rule30AgedLeftDiagonals (resetAge)
open Rule30Realization (evol)
open Rule30VacuumGapAncestry (Uniform white_or_black_ancestor)

private theorem edge_black{x : Int → Bool} {anchor : Int}
    (white : ∀ i < anchor, x i = false) (seed : x anchor = true) (t : Nat) :
    Ld x anchor 0 t = true := by
  induction t with
  | zero => simpa [Ld, evol] using seed
  | succ t ih => rw [Ld_zero_succ white, ih]

/-- Every sufficiently old interval with these endpoints in the
left-moving frame contains a black cell. The western anchor must
start black, and all cells west of it must start white. -/
theorem aged_black_witness {x : Int → Bool} {anchor : Int}
    (white : ∀ i < anchor, x i = false) (seed : x anchor = true)
    (lo t : Nat) (pos : 1 ≤ lo) (age : resetAge lo + (lo+1)/2 ≤ t) :
    ∃ j, lo ≤ j ∧ j ≤ lo+2^(lo+1)+2 ∧ Ld x anchor j t = true := by
  classical
  by_cases found : ∃ j, lo ≤ j ∧ j ≤ lo+2^(lo+1)+2 ∧ Ld x anchor j t = true
  · exact found
  exfalso
  let hi := lo+2^(lo+1)+2
  let h := (lo+1)/2
  let l := anchor-(t:Int)+(lo:Int)
  let r := anchor-(t:Int)+(hi:Int)
  have hlohi : lo ≤ hi := Nat.le_trans (Nat.le_add_right lo (2^(lo+1)))
    (Nat.le_add_right (lo+2^(lo+1)) 2)
  have w : Uniform (evol x t) l r false := by
    intro i low high
    let j := (i-(anchor-(t:Int))).toNat
    have locate : anchor-(t:Int)+(j:Int)=i := by dsimp [j,l] at *; omega
    have left : lo ≤ j := by dsimp [l] at low; omega
    have right : j ≤ hi := by dsimp [r] at high; omega
    have val : Ld x anchor j t = evol x t i := by unfold Ld; rw [locate]
    cases bit : Ld x anchor j t
    · exact val.symm.trans bit
    · exact (found ⟨j,left,right,bit⟩).elim
  have fit : l ≤ r := by dsimp [l,r]; omega
  rcases white_or_black_ancestor x fit (show h ≤ t by dsimp [h]; omega) w with vac | ⟨d,_,dh,slab⟩
  · have impossible := vac (anchor-((t-h:Nat):Int)) (by dsimp [l,h]; omega)
      (by dsimp [r]; omega)
    have black := edge_black white seed (t-h)
    simp [Ld, impossible] at black
  · have old : resetAge lo ≤ t-d := by dsimp [h] at dh; omega
    obtain ⟨j,jlo,jhi,jwhite⟩ := Rule30AgedLeftDiagonals.Ld_white_witness_after_reset white lo (t-d) pos old
    have jfit : (j:Int)+2 ≤ (hi:Int) := by
      exact_mod_cast (show j+2 ≤ hi from Nat.add_le_add_right jhi 2)
    have black := slab (anchor-((t-d:Nat):Int)+(j:Int)) (by dsimp [l]; omega)
      (by dsimp [r]; omega)
    simp only [Ld] at jwhite
    rw [black] at jwhite
    contradiction

/-- The leading bit of a positive integer in its dyadic band. -/
private theorem bit_at_top {x k : Nat} (lo : 2^k ≤ x) (hi : x < 2^(k+1)) :
    x.testBit k = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have pos := Nat.two_pow_pos k
  have low : 1 ≤ x / 2^k := (Nat.le_div_iff_mul_le pos).mpr (by simpa using lo)
  have high : x / 2^k < 2 := (Nat.div_lt_iff_lt_mul pos).mpr (by rw [Nat.pow_succ] at hi; omega)
  rw [show x / 2^k = 1 by omega]
  rfl

/-- Bits above the dyadic band are white. -/
private theorem bit_past_top {x k i : Nat} (bound : x < 2^(k+1)) (pos : k < i) :
    x.testBit i = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt
    (Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) (by omega)))]
  rfl

/-- At fixed depth from the western edge, after the lower wall is
farther than the whole band, we can evolve it as an ordinary
full-line Rule 30 prefix. -/
private theorem moving_band_agreement {L k B T : Nat} (lo : 2^k ≤ L) (hi : L < 2^(k+1))
    (near : B+1 ≤ T) (b : Nat → Bool) :
    let seed : Int → Bool := fun i =>
      if 0 ≤ i then (drivenL L b T).testBit (k+T-i.toNat) else false
    ∀ s j, j ≤ B →
      Ld seed 0 j s = (drivenL L b (T+s)).testBit (k+T+s-j) := by
  dsimp only
  intro s
  induction s with
  | zero =>
    intro j _
    simp [Ld, evol]
  | succ s ih =>
    intro j hj
    have band := drivenL_band_all_b b lo hi (T+s)
    have next := drivenL_band_all_b b lo hi (T+(s+1))
    let seed : Int → Bool := fun i =>
      if 0 ≤ i then (drivenL L b T).testBit (k+T-i.toNat) else false
    change Ld seed 0 j (s+1) = (drivenL L b (T+(s+1))).testBit (k+T+(s+1)-j)
    have white : ∀ i < 0, seed i = false := by intro i lt; simp [seed, show ¬0 ≤ i by omega]
    have hband := bit_at_top band.1 band.2
    have hstep := testBit_drivenL_succ_succ L b (T+s) (k+T+s-j)
    cases j with
    | zero =>
      rw [Ld_zero_succ white, ih 0 (by omega)]
      simpa only [Nat.sub_zero, Nat.add_assoc] using
        hband.trans (bit_at_top next.1 next.2).symm
    | succ j =>
      cases j with
      | zero =>
        rw [Ld_one_succ white, ih 0 (by omega), ih 1 (by omega)]
        simp only [Nat.sub_zero]
        rw [show k+T+(s+1)-1=k+T+s by omega]
        have step := testBit_drivenL_succ_succ L b (T+s) (k+T+s-1)
        rw [show k+T+s-1+1=k+T+s by omega,
          show k+T+s-1+2=k+(T+s)+1 by omega,
          bit_past_top band.2 (by omega), show k+T+s=k+(T+s) by omega, hband] at step
        simpa [Nat.add_assoc, hband] using step.symm
      | succ j =>
        rw [Ld_step, ih j (by omega), ih (j+1) (by omega), ih (j+2) hj]
        have step := testBit_drivenL_succ_succ L b (T+s) (k+T+s-(j+2))
        rw [show k+T+s-(j+2)+1=k+T+(s+1)-(j+2) by omega,
          show k+T+s-(j+2)+2=k+T+s-j by omega] at step
        have mid : k+T+(s+1)-(j+2)=k+T+s-(j+1) := by omega
        rw [mid] at step
        change _ = (drivenL L b (T+(s+1))).testBit (k+T+(s+1)-(j+2))
        rw [mid]
        simpa only [Nat.add_assoc] using step.symm

/-- At every sufficiently late age and every fixed inward depth
there is a black bit at that depth or farther inside the orbit's
moving top edge. This holds for arbitrary driving. -/
theorem driven_black_witness {L k : Nat} (lo : 2^k ≤ L) (hi : L < 2^(k+1))
    (b : Nat → Bool) (d t : Nat) (pos : 1 ≤ d)
    (age : d+2^(d+1)+3+resetAge d+(d+1)/2 ≤ t) :
    ∃ j, d ≤ j ∧ j ≤ d+2^(d+1)+2 ∧
      (drivenL L b t).testBit (k+t-j) = true := by
  let B := d+2^(d+1)+2
  let T := B+1
  let seed : Int → Bool := fun i =>
    if 0 ≤ i then (drivenL L b T).testBit (k+T-i.toNat) else false
  have white : ∀ i < 0, seed i = false := by intro i lt; simp [seed, show ¬0 ≤ i by omega]
  have band := drivenL_band_all_b b lo hi T
  have top : seed 0 = true := by simpa [seed] using bit_at_top band.1 band.2
  have a : resetAge d+(d+1)/2 ≤ t-T := by dsimp [T,B]; omega
  obtain ⟨j,jlo,jhi,black⟩ := aged_black_witness white top d (t-T) pos a
  refine ⟨j,jlo,jhi,?_⟩
  have eq := moving_band_agreement lo hi (B := B) (T := T) (by omega) b (t-T) j jhi
  change Ld seed 0 j (t-T) = (drivenL L b (T+(t-T))).testBit (k+T+(t-T)-j) at eq
  have sum : T+(t-T)=t := by dsimp [T,B]; omega
  have index : k+T+(t-T)-j=k+t-j := by omega
  rw [sum, index] at eq
  exact eq.symm.trans black

def PointsLeft (x : Field) : Prop := x 0 = true ∧ ∀ j < 0, x j = false

/-- On each bounded band, a late orbit follows Rule 30 in the edge frame. -/
def LateEdge (a : Nat → Field) : Prop :=
  (∀ t, PointsLeft (a t)) ∧
  ∀ B : Nat, ∃ T, ∀ t ≥ T, ∀ j ≤ (B : Int), evolve (a t) 1 j = a (t+1) j

private theorem evolve_at {a : Nat → Field} {B T : Nat}
    (step : ∀ t ≥ T, ∀ j ≤ (B : Int), evolve (a t) 1 j = a (t+1) j)
    (t : Nat) (old : T ≤ t) (n : Nat) (j : Int) (fit : j ≤ B) :
    evolve (a t) n j = a (t+n) j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [show evolve (a t) (n+1) j = rule (evolve (a t) n (j-2))
        (evolve (a t) n (j-1)) (evolve (a t) n j) from rfl,
      ih _ (by omega), ih _ (by omega), ih _ fit]
    exact step (t+n) (by omega) j fit

/-- The left edge keeps its place in this frame, black with white to its left. -/
theorem evolve_left {x : Field} (edge : PointsLeft x) (t : Nat) :
    PointsLeft (evolve x t) := by
  induction t with
  | zero => exact edge
  | succ n ih =>
    obtain ⟨hit, vac⟩ := ih
    refine ⟨?_, fun j h => ?_⟩
    · change rule (evolve x n (-2)) (evolve x n (-1)) (evolve x n 0) = true
      rw [vac (-2) (by decide), vac (-1) (by decide), hit]
      rfl
    · simp [evolve, rule, vac _ (by omega : j-2<0), vac _ (by omega : j-1<0), vac _ h]

/-- Read from its left edge, a row with leftmost black cell `0` satisfies the diagonal recurrence. -/
theorem recurrence_of_evolve {x : Field} (edge : PointsLeft x) :
    Recurrence (fun i t => evolve x t i) := by
  refine ⟨fun t => ?_, fun t => ?_, fun i t => ?_⟩
  · change evolve x (t+1) 0 = evolve x t 0
    rw [(evolve_left edge (t+1)).1, (evolve_left edge t).1]
  · change rule (evolve x t (-1)) (evolve x t 0) (evolve x t 1) = _
    rw [(evolve_left edge t).2 (-1) (by decide)]
    simp [rule]
  · simp only [Int.natCast_add]
    change rule (evolve x t ((i:Int)+2-2)) (evolve x t ((i:Int)+2-1))
      (evolve x t (i+2)) = _
    rw [show (i:Int)+2-2=i by omega, show (i:Int)+2-1=i+1 by omega, rule]
    rfl

private theorem late_clocks {a : Nat → Field} (ha : LateEdge a) (i : Nat) :
    ∃ T, PeriodFrom (fun t => a t i) T (2^i) := by
  obtain ⟨T, step⟩ := ha.2 i
  refine ⟨T+2^i, fun t ht => ?_⟩
  change T+2^i ≤ t at ht
  have clock := uniform_period (recurrence_of_evolve (ha.1 T)) i (t-T) (by omega)
  simp only at clock
  rw [evolve_at step T (by omega) _ _ (by omega),
    evolve_at step T (by omega) _ _ (by omega)] at clock
  have fit : T ≤ t := Nat.le_trans (Nat.le_add_right T _) ht
  have split : T+(t-T)=t := Nat.add_sub_of_le fit
  rwa [← Nat.add_assoc, split] at clock

private theorem equal_of_period {a b : Nat → Bool} {P : Nat}
    (pos : 0 < P) (ha : PeriodFrom a 0 P) (hb : PeriodFrom b 0 P)
    (same : ∃ T, ∀ t ≥ T, a t = b t) (t : Nat) : a t = b t := by
  obtain ⟨T, eq⟩ := same
  have large := Nat.le_mul_of_pos_right T pos
  have late := eq (t+T*P) (by omega)
  rwa [period_mul ha T t (Nat.zero_le _), period_mul hb T t (Nat.zero_le _)] at late

/-- Finite bands settle on compatible periodic phases. The strip uses
the original time origin on each band, regardless of its settling age. -/
theorem late_edge_recurrent_strip {a : Nat → Field} (ha : LateEdge a) :
    ∃ d : Nat → Nat → Bool, Recurrence d ∧ d 0 0 = true ∧
      (∀ i, PeriodFrom (d i) 0 (2^i)) ∧
      ∀ i, ∃ T, ∀ t ≥ T, d i t = a t i := by
  classical
  let T (i : Nat) := (late_clocks ha i).choose
  have clock (i : Nat) : PeriodFrom (fun t => a t i) (T i) (2^i) :=
    (late_clocks ha i).choose_spec
  let d (i t : Nat) := a (t+T i*2^i) i
  have period (i : Nat) : PeriodFrom (d i) 0 (2^i) := by
    intro t _
    have large := Nat.le_mul_of_pos_right (T i) (Nat.two_pow_pos i)
    unfold d
    rw [Nat.add_right_comm]
    exact clock i _ (by omega)
  have agree (i : Nat) : ∀ t ≥ T i, d i t = a t i :=
    fun t late => period_mul (clock i) (T i) t late
  have front (t : Nat) : d 0 t = true := (ha.1 _).1
  refine ⟨d, ⟨fun t => (front (t+1)).trans (front t).symm, ?_, ?_⟩,
    front 0, period, fun i => ⟨T i, agree i⟩⟩
  · intro t
    obtain ⟨A, step⟩ := ha.2 1
    apply equal_of_period (P := 2^1) (by decide)
      (a := fun s => d 1 (s+1)) (b := fun s => d 0 s || d 1 s)
    · intro s _
      dsimp only
      rw [Nat.add_right_comm, period 1 _ (by omega)]
    · intro s _
      dsimp only
      simp only [front, Bool.true_or]
    · refine ⟨A+T 0+T 1, fun s hs => ?_⟩
      rw [agree 1 _ (by omega), agree 0 _ (by omega), agree 1 _ (by omega)]
      simpa [evolve, rule, (ha.1 s).2 (-1) (by decide)]
        using (step s (by omega) 1 (by omega)).symm
  · intro i t
    obtain ⟨A, step⟩ := ha.2 (i+2)
    have wideClock (j : Nat) (fit : j ≤ i+2) :
        PeriodFrom (d j) 0 (2^(i+2)) := by
      intro s _
      have h := period_mul (period j) (2^(i+2-j)) s (Nat.zero_le _)
      rwa [← Nat.pow_add, show i+2-j+j=i+2 by omega] at h
    apply equal_of_period (P := 2^(i+2)) (Nat.two_pow_pos _)
      (a := fun s => d (i+2) (s+1))
      (b := fun s => xor (d i s) (d (i+1) s || d (i+2) s))
    · intro s _
      dsimp only
      rw [Nat.add_right_comm, period _ _ (by omega)]
    · intro s _
      dsimp only
      rw [wideClock i (by omega) s (by omega), wideClock (i+1) (by omega) s (by omega),
        period _ s (by omega)]
    · refine ⟨A+T i+T (i+1)+T (i+2), fun s hs => ?_⟩
      rw [agree (i+2) _ (by omega), agree i _ (by omega), agree (i+1) _ (by omega),
        agree (i+2) _ (by omega)]
      have h := (step s (by omega) (i+2:Nat) (by omega)).symm
      change a (s+1) (i+2:Nat) = rule (a s (((i+2:Nat):Int)-2))
        (a s (((i+2:Nat):Int)-1)) (a s (i+2:Nat)) at h
      rwa [show ((i+2:Nat):Int)-2=i by omega,
        show ((i+2:Nat):Int)-1=(i+1:Nat) by omega, rule] at h

/-- Cofinal white diagonals followed two cells later by a black diagonal,
uniformly at all sufficiently late ages of this orbit. -/
theorem late_edge_anchors {a : Nat → Field} (ha : LateEdge a) (lo : Nat) :
    ∃ J ≥ lo, ∃ A, ∀ t ≥ A, a t J = false ∧ a t (J+2:Nat) = true := by
  obtain ⟨d, rec, edge, clocks, agree⟩ := late_edge_recurrent_strip ha
  have commonClock (m : Nat) : ∃ p, 0 < p ∧ ∀ j ≤ m, PeriodFrom (d j) 0 p := by
    refine ⟨2^m, Nat.two_pow_pos m, fun j hj t _ => ?_⟩
    have h := period_mul (clocks j) (2^(m-j)) t (Nat.zero_le _)
    rwa [← Nat.pow_add, show m-j+j=m by omega] at h
  obtain ⟨J, low, white, black⟩ := Rule30RootedWhiteReturns.unbounded_anchors rec edge commonClock lo
  obtain ⟨A, first⟩ := agree J
  obtain ⟨B, second⟩ := agree (J+2)
  exact ⟨J, low, A+B, fun t old =>
    ⟨(first t (by omega)).symm.trans (white t), (second t (by omega)).symm.trans (black t)⟩⟩

/-- The synchronized inverse argument applies to any late moving edge.
A fixed spatially and temporally periodic model cannot copy a sufficiently
wide band, uniformly in its phase. -/
theorem late_edge_no_cyclic {a : Nat → Field} (ha : LateEdge a)
    {q : Nat} (qp : 0 < q) (cap k : Nat) :
    ∃ E T : Nat, ∀ t ≥ T, ∀ y : Field, Periodic q y →
      (∃ P : Nat, 0 < P ∧ P ≤ cap ∧ evolve y P = y) →
      ¬Match (-(q:Int)+2*k) E (a t) y := by
  induction k with
  | zero =>
    refine ⟨0,0,fun t _ y yp _ agree => ?_⟩
    have zero := agree (-(q:Int)) (by omega) (by omega)
    have one := agree 0 (by omega) (by omega)
    have vac := (ha.1 t).2 (-(q:Int)) (by omega)
    have seed := (ha.1 t).1
    have chain := yp (-(q:Int))
    rw [show -(q:Int)+(q:Int)=0 by omega,←one,←zero,seed,vac] at chain
    contradiction
  | succ k ih =>
    obtain ⟨E,T,barrier⟩ := ih
    obtain ⟨J,jlarge,U,anchor⟩ := late_edge_anchors ha (E+2*k+2*cap+5)
    obtain ⟨V, step⟩ := ha.2 (J+3)
    refine ⟨J+3,T+U+V+1,fun t late y yp model obs => ?_⟩
    obtain ⟨P,pp,pc,cyc⟩ := model
    let z := evolve y (P-1)
    have prev : evolve z 1 = y := by
      rw [show evolve z 1=evolve y ((P-1)+1) from (evolve_add ..).symm,Nat.sub_add_cancel pp,cyc]
    have cycZ : evolve z P = z := by
      change evolve (evolve y (P-1)) P=evolve y (P-1)
      rw [←evolve_add,Nat.add_comm (P-1) P,evolve_add,cyc]
    have copied := forward obs (P-1)
    have zw : z J = false := by
      have h := copied J (by omega) (by omega)
      rw [evolve_at step t (by omega) _ _ (by omega)] at h
      exact h.symm.trans (anchor _ (by omega)).1
    have zb : z (J+2:Nat) = true := by
      have h := copied (J+2:Nat) (by omega) (by omega)
      rw [evolve_at step t (by omega) _ _ (by omega)] at h
      exact h.symm.trans (anchor _ (by omega)).2
    have input : Match (-(q:Int)+2*(k+1:Nat)) (J+3:Nat) (evolve (a (t-1)) 1) (evolve z 1) := by
      intro j lo hi
      rw [step _ (by omega) _ hi,Nat.sub_add_cancel (by omega : 1 ≤ t),prev]
      exact obs j lo hi
    have before := restore (J:=(J:Int)) input (by omega)
      ((anchor (t-1) (by omega)).1.trans zw.symm)
      (by simpa using (anchor (t-1) (by omega)).2) (by simpa using zb)
    apply barrier (t-1) (by omega) z (evolve_periodic yp _) ⟨P,pp,pc,cycZ⟩
    intro j lo hi
    exact before j (by omega) (by omega)

theorem late_edge_no_periodic_strip {a : Nat → Field} (ha : LateEdge a) (b q : Nat) (pos : 0 < q) :
    ∃ E ≥ b, ∃ T, ∀ t ≥ T, ∀ y : Field, Periodic q y → ¬Match b E (a t) y := by
  let R := 2^q
  let k := b+q+2*R
  obtain ⟨E,T,impossible⟩ := late_edge_no_cyclic ha pos R k
  obtain ⟨U, step⟩ := ha.2 (max E b)
  refine ⟨max E b,by omega,T+U,fun t late y yp obs => ?_⟩
  obtain ⟨h,lt,back⟩ := periodic_state_returns (n:=R) pos yp (Nat.le_refl _)
  have cycle : evolve (evolve y R) (R-h) = evolve y R := by
    rw [back,←evolve_add,Nat.add_sub_of_le (Nat.le_of_lt lt),back]
  apply impossible (t+R) (by omega) (evolve y R) (evolve_periodic yp R) ⟨R-h,by omega,by omega,cycle⟩
  intro j lo hi
  have hit := forward obs R j (by dsimp [k] at lo; omega) (by omega)
  rwa [evolve_at step t (by omega) R j (by omega)] at hit

open Rule30LeftUnbounded (code code_lt code_inj pigeonhole lcmAll lcmAll_pos dvd_lcmAll)

private theorem evolve_left_congr {x y : Field} (h : Nat) (j : Int)
    (same : ∀ i, j-2*h ≤ i → i ≤ j → x i = y i) : evolve x h j = evolve y h j := by
  induction h generalizing j with
  | zero => exact same j (by omega) (by omega)
  | succ h ih =>
    simp only [evolve, ih (j-2) (fun i lo hi => same i (by omega) (by omega)),
      ih (j-1) (fun i lo hi => same i (by omega) (by omega)),
      ih j (fun i lo hi => same i (by omega) hi)]

private theorem evolve_left_injective {x y : Field} (h : Nat) (j : Int)
    (same : ∀ i, j-2*h < i → i ≤ j → x i = y i)
    (image : evolve x h j = evolve y h j) : x (j-2*h) = y (j-2*h) := by
  induction h generalizing j with
  | zero => simpa [evolve] using image
  | succ h ih =>
    have mid := evolve_left_congr h (j-1) (fun i lo hi => same i (by omega) (by omega))
    have east := evolve_left_congr h j (fun i lo hi => same i (by omega) hi)
    have image' : evolve x h (j-2) = evolve y h (j-2) := by
      simp only [evolve, mid, east, rule] at image
      exact Bool.xor_left_inj.mp image
    rw [show j-2*(h+1:Nat)=j-2-2*h by omega]
    exact ih (j-2) (fun i lo hi => same i (by omega) (by omega)) image'

private theorem evolve_shift (x : Field) (n : Nat) (j q : Int) :
    evolve (fun i => x (i+q)) n j = evolve x n (j+q) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    simp only [evolve, ih, show j-2+q=j+q-2 by omega, show j-1+q=j+q-1 by omega]

private theorem periodic_model {x : Field} {b E q : Nat} (pos : 0 < q)
    (repeatRow : ∀ i : Int, b ≤ i → i ≤ E → x (i+q)=x i) :
    ∃ y : Field, Periodic q y ∧ Match b E x y := by
  let y (i : Int) := x ((b:Int)+(i-b)%q)
  refine ⟨y, ?_, ?_⟩
  · intro j
    unfold y
    rw [show j+(q:Int)-b=j-b+1*q by omega, Int.add_mul_emod_self_right]
  · have reduce (j : Nat) (fit : b+j ≤ E) : x (b+j:Nat) = x (b+j%q:Nat) := by
      induction j using Nat.strongRecOn with
      | ind j ih =>
        by_cases small : j < q
        · rw [Nat.mod_eq_of_lt small]
        · have e := repeatRow (b+(j-q):Nat) (by omega) (by omega)
          have cast : ((b+(j-q):Nat):Int)+q=(b+j:Nat) := by omega
          rw [cast] at e
          rw [e, ih (j-q) (by omega) (by omega)]
          congr 2
          rw [← Nat.add_mod_right, show j-q+q=j by omega]
    intro i low high
    let j := (i-b).toNat
    have place : i=(b+j:Nat) := by dsimp [j]; omega
    rw [place]
    simpa [y, Int.natCast_emod, show (b:Int)+j-b=j by omega] using reduce j (by omega)

/-- A finite return over time lag h forces a spatially periodic interior
with a period bounded by the number of 2h-bit eastern carries. -/
theorem late_edge_return_model {x : Field} {b h E : Nat} (pos : 0 < h)
    (returns : ∀ j : Int, b ≤ j → j ≤ (E+2^(2*h)+h:Nat) → evolve x h (j+h)=x j) :
    ∃ q, 0 < q ∧ q ≤ 2^(2*h) ∧ ∃ y : Field, Periodic q y ∧ Match b E x y := by
  let N := 2^(2*h)
  let word (i r : Nat) := x ((E+i:Nat)+(r:Int)+1)
  let key (i : Nat) := code (word i) (2*h)
  obtain ⟨i,j,lt,bound,eq⟩ : ∃ i j : Nat, i<j ∧ j≤N ∧ key i=key j := by
    apply Classical.byContradiction
    intro no
    have tooMany := pigeonhole N (N+1) key (fun u _ => code_lt (word u) _)
      (fun u v hu hv e => by
        rcases Nat.lt_trichotomy u v with uv | uv | uv
        · exact False.elim (no ⟨u,v,uv,by omega,e⟩)
        · exact uv
        · exact False.elim (no ⟨v,u,uv,by omega,e.symm⟩))
    omega
  let q := j-i
  have good : 0 < q := by dsimp [q]; omega
  have keyEq := code_inj _ _ _ eq
  have start (z : Int) (lo : (E+i:Nat)<z) (hi : z≤(E+i:Nat)+2*h) : x (z+q)=x z := by
    let r := (z-(E+i:Nat)-1).toNat
    have ri : (E+i:Nat)+(r:Int)+1=z := by dsimp [r]; omega
    have rj : (E+j:Nat)+(r:Int)+1=z+q := by dsimp [q]; omega
    have same := keyEq r (by dsimp [r]; omega)
    change x ((E+i:Nat)+(r:Int)+1)=x ((E+j:Nat)+(r:Int)+1) at same
    simpa only [ri,rj] using same.symm
  have addOne (z : Int) (lo : b ≤ z) (hi : z ≤ (E+i:Nat))
      (neighbors : ∀ v, z < v → v ≤ z+2*h → x (v+q)=x v) : x (z+q)=x z := by
    have west := evolve_left_injective (x := fun v => x (v+q)) (y := x) h (z+2*h)
      (fun v low high => neighbors v (by omega) high)
    rw [show z+2*h-2*h=z by omega] at west
    apply west
    have maxBound : ((E+2^(2*h)+h:Nat):Int) = (E:Int)+(N:Int)+h := by
      simp only [N, Int.natCast_add]
    rw [evolve_shift, show z+2*h+q=(z+h+q)+h by omega, show z+2*h=(z+h)+h by omega,
      returns _ (by omega) (by rw [maxBound]; dsimp [q]; omega),
      returns _ (by omega) (by rw [maxBound]; omega)]
    exact neighbors (z+h) (by omega) (by omega)
  have extend (n : Nat) (fit : b ≤ (E+i:Nat)-(n:Int)) :
      ∀ z : Int, (E+i:Nat)-(n:Int) < z → z ≤ (E+i:Nat)+2*h → x (z+q)=x z := by
    induction n with
    | zero => simpa using start
    | succ n ih =>
      intro z low high
      by_cases last : z=(E+i:Nat)-(n:Int)
      · apply addOne z (by omega) (by omega)
        intro v vlo vhi
        exact ih (by omega) v (by omega) (by omega)
      · exact ih (by omega) z (by omega) high
  refine ⟨q,good,by dsimp [q]; omega, periodic_model good ?_⟩
  intro z low high
  have nontop : z ≤ (E+i:Nat) := by omega
  exact addOne z low nontop (fun v vlo vhi => by
    let n := ((E+i:Nat)-(z:Int)).toNat
    have zAt : (E+i:Nat)-(n:Int)=z := by dsimp [n]; omega
    exact extend n (by omega) v (by omega) (by omega))

theorem late_edge_no_fixed_return {a : Nat → Field} (ha : LateEdge a) (d h : Nat) (pos : 0 < h) :
    ∃ E ≥ d, ∃ T, ∀ s ≥ T,
      ¬∀ j : Int, d ≤ j → j ≤ E → a (s+h) (j+h) = a s j := by
  let N := 2^(2*h)
  obtain ⟨E, low, T, excludes⟩ := late_edge_no_periodic_strip ha d (lcmAll N) (lcmAll_pos N)
  obtain ⟨U, step⟩ := ha.2 (E+N+2*h)
  have room : E ≤ E+N+h := Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)
  refine ⟨E+N+h, Nat.le_trans low room, T+U, fun s late agreement => ?_⟩
  have returns (j : Int) (lo : d ≤ j) (hi : j ≤ (E+N+h:Nat)) :
      evolve (a s) h (j+h)=a s j := by
    rw [evolve_at step s (by omega) h _ (by omega)]
    exact agreement j lo hi
  obtain ⟨q, positive, small, y, period, identify⟩ := late_edge_return_model pos returns
  exact excludes s (by omega) y (periodic_multiple period (dvd_lcmAll N q positive small)) identify

/-- If every finite prefix of a pointed profile returns, its eastern
tail cannot be spatially periodic. A single return per width suffices. -/
theorem recurrent_edge_no_periodic_tail {x : Field} (edge : PointsLeft x)
    (recurrent : ∀ E : Nat, ∃ P, 0 < P ∧ ∀ j ≤ (E:Int), evolve x P j = x j)
    (b q : Nat) (pos : 0 < q) :
    ¬∀ j : Int, b ≤ j → x (j+q)=x j := by
  intro periodic
  have ha : LateEdge (evolve x) := by
    refine ⟨evolve_left edge, fun B => ⟨0,fun t _ j _ => ?_⟩⟩
    rw [← evolve_add]
  obtain ⟨E, _, T, excludes⟩ := late_edge_no_periodic_strip ha b q pos
  obtain ⟨y, per, matchModel⟩ := periodic_model (E:=E) pos (fun j lo _ => periodic j lo)
  obtain ⟨P, positive, returns⟩ := recurrent E
  have again (n : Nat) : ∀ j ≤ (E:Int), evolve x (n*P) j=x j := by
    induction n with
    | zero => simp [evolve]
    | succ n ih =>
      intro j hi
      rw [Nat.succ_mul, evolve_add]
      exact (evolve_left_congr P j (fun i _ high => ih i (by omega))).trans (returns j hi)
  have old := Nat.le_mul_of_pos_right T positive
  exact excludes (T*P) old y per (fun j lo hi => (again T j hi).trans (matchModel j lo hi))

/-- Index the packed row by distance east of its moving top bit. -/
def drivenEdge (L k : Nat) (b : Nat → Bool) (t : Nat) (j : Int) : Bool :=
  if j ≤ (k+t:Nat) then (drivenL L b t).testBit (((k+t:Nat):Int)-j).toNat else false

private theorem drivenEdge_nat (L k : Nat) (b : Nat → Bool) (t j : Nat) (h : j ≤ k+t) :
    drivenEdge L k b t j = (drivenL L b t).testBit (k+t-j) := by
  have fit : (j:Int) ≤ (k+t:Nat) := by omega
  rw [drivenEdge, ite_eq_left fit, show (((k+t:Nat):Int)-(j:Int)).toNat=k+t-j by omega]

private theorem driven_edge_step (L k : Nat) (b : Nat → Bool) (B t : Nat)
    (ht : B+1 ≤ t) (j : Int) (hj : j ≤ B) :
    evolve (drivenEdge L k b t) 1 j = drivenEdge L k b (t+1) j := by
  let d := (((k+t:Nat):Int)-j).toNat
  have h0 : j ≤ (k+t:Nat) := by omega
  have h1 : j-1 ≤ (k+t:Nat) := by omega
  have h2 : j-2 ≤ (k+t:Nat) := by omega
  have next : j ≤ (k+(t+1):Nat) := by omega
  change rule (drivenEdge L k b t (j-2)) (drivenEdge L k b t (j-1)) (drivenEdge L k b t j) =
    drivenEdge L k b (t+1) j
  rw [drivenEdge, ite_eq_left h2, drivenEdge, ite_eq_left h1, drivenEdge, ite_eq_left h0,
    drivenEdge, ite_eq_left next,
    show (((k+t:Nat):Int)-(j-2)).toNat=d+2 by dsimp [d]; omega,
    show (((k+t:Nat):Int)-(j-1)).toNat=d+1 by dsimp [d]; omega,
    show (((k+(t+1):Nat):Int)-j).toNat=d+1 by dsimp [d]; omega]
  exact (testBit_drivenL_succ_succ L b t d).symm

theorem driven_late_edge {L k : Nat} (lo : 2^k ≤ L) (hi : L < 2^(k+1)) (b : Nat → Bool) :
    LateEdge (drivenEdge L k b) := by
  refine ⟨fun t => ⟨?_, ?_⟩, fun B => ⟨B+1, fun t ht j hj => driven_edge_step L k b B t ht j hj⟩⟩
  · have band := drivenL_band_all_b b lo hi t
    rw [show (0:Int)=(0:Nat) from rfl, drivenEdge_nat _ _ _ _ _ (by omega), Nat.sub_zero]
    exact bit_at_top band.1 band.2
  · intro j west
    have le : j ≤ (k+t:Nat) := by omega
    rw [drivenEdge, ite_eq_left le]
    exact bit_past_top (drivenL_band_all_b b lo hi t).2 (by omega)

/-- A white diagonal and a black diagonal two places deeper occur within
an explicit band. The band and settling age are uniform in the drive. -/
theorem driven_edge_anchor {L k : Nat} (lo : 2^k ≤ L) (hi : L < 2^(k+1))
    (b : Nat → Bool) (m : Nat) (pos : 1 ≤ m) :
    let p := 2^m
    let B := 2^p * 2^p + 2
    ∃ j, m ≤ j ∧ j+2 ≤ B ∧ ∀ t ≥ B+1+2^B,
      drivenEdge L k b t j = false ∧ drivenEdge L k b t (j+2 : Nat) = true := by
  let a := drivenEdge L k b
  let p := 2^m
  let B := 2^p * 2^p + 2
  let T := B+1
  have late := driven_late_edge lo hi b
  obtain ⟨d, rec, edge, clocks, agree⟩ := late_edge_recurrent_strip late
  have recur (i : Nat) : ∃ q, 0<q ∧ PeriodFrom (d i) 0 q :=
    ⟨2^i,Nat.two_pow_pos _,clocks i⟩
  have common (i : Nat) (fit : i≤m) : PeriodFrom (d i) 0 p := by
    intro t _
    have h := period_mul (clocks i) (2^(m-i)) t (Nat.zero_le _)
    rwa [← Nat.pow_add, show m-i+i=m by omega] at h
  obtain ⟨j, low, high, _, white, anti⟩ :=
    Rule30RootedWhiteReturns.first_clock_loss rec edge recur (Nat.two_pow_pos m) pos common
  have hit : ∃ t, d (j+1) t=true := by
    cases h : d (j+1) 0 with
    | false => exact ⟨0+p,by rw [anti 0,h]; rfl⟩
    | true => exact ⟨0,h⟩
  obtain ⟨q,hq⟩ := hit
  have latch (n : Nat) : d (j+2) (q+1+n)=true := by
    induction n with
    | zero => simp [rec.2.2,white,hq]
    | succ n ih =>
      rw [show q+1+(n+1)=(q+1+n)+1 by omega,rec.2.2,white,ih]
      simp
  have black (t : Nat) : d (j+2) t=true := by
    have lt := latch (t+(q+1)*2^(j+2)-(q+1))
    have enough := Nat.le_mul_of_pos_right (q+1) (Nat.two_pow_pos (j+2))
    rwa [show q+1+(t+(q+1)*2^(j+2)-(q+1))=t+(q+1)*2^(j+2) by omega,
      period_mul (clocks (j+2)) _ t (Nat.zero_le _)] at lt
  have step : ∀ t ≥ T, ∀ i ≤ (B : Int), evolve (a t) 1 i = a (t+1) i :=
    fun t age i fit => driven_edge_step L k b B t age i fit
  have settled (i : Nat) (fit : i≤B) (t : Nat) (old : T+2^B≤t) : d i t = a t i := by
    have localClock : PeriodFrom (fun s => a s i) (T+2^B) (2^i) := by
      intro s hs
      change T+2^B≤s at hs
      have power := Nat.pow_le_pow_right (by decide : 0<2) fit
      have h := uniform_period (recurrence_of_evolve (late.1 T)) i (s-T) (by omega)
      simp only at h
      have sum : T+(s-T)=s := Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_right T _) hs)
      rw [evolve_at step T (by omega) _ _ (by omega),
        evolve_at step T (by omega) _ _ (by omega), ← Nat.add_assoc, sum] at h
      exact h
    obtain ⟨U, same⟩ := agree i
    have far := Nat.le_mul_of_pos_right U (Nat.two_pow_pos i)
    have h := same (t+U*2^i) (by omega)
    change d i (t+U*2^i) = a (t+U*2^i) i at h
    rwa [period_mul (clocks i) U t (Nat.zero_le _), period_mul localClock U t old] at h
  change j+1 ≤ 2^p * 2^p + 1 at high
  have bound : j+2≤B := by dsimp [B]; omega
  exact ⟨j,low,bound,fun t age =>
    ⟨(settled j (by omega) t age).symm.trans (white t),
      (settled (j+2) bound t age).symm.trans (black t)⟩⟩

private theorem late_edge_no_short_return {a : Nat → Field} (ha : LateEdge a) (d H : Nat) :
    ∃ E ≥ d, ∃ T, ∀ s ≥ T, ∀ h ≤ H, 0 < h →
      ¬∀ j : Int, d ≤ j → j ≤ E → a (s+h) (j+h) = a s j := by
  induction H with
  | zero => exact ⟨d,by omega,0,fun _ _ _ hle hp => by omega⟩
  | succ H ih =>
    obtain ⟨E, low, T, old⟩ := ih
    obtain ⟨F, _, U, latest⟩ := late_edge_no_fixed_return ha d (H+1) (by omega)
    refine ⟨max E F,by omega,T+U,fun s hs h hh hp agree => ?_⟩
    by_cases small : h ≤ H
    · exact old s (by omega) h small hp (fun j lo hi => agree j lo (by omega))
    · have eq : h=H+1 := by omega
      subst h
      exact latest s (by omega) (fun j lo hi => agree j lo (by omega))

private theorem low_bit_eq {x y w i : Nat} (same : x % 2^w = y % 2^w) (fit : i<w) :
    x.testBit i = y.testBit i := by
  have eq := congrArg (fun z : Nat => z.testBit i) same
  simpa [Nat.testBit_mod_two_pow, fit] using eq

/-- Uniform in the repeat lag, collisions at large ages lose arbitrarily
many bits from the moving top edge. The age threshold may depend on the
drive and the requested deficit. -/
theorem driven_residue_deficit {L k : Nat} (lo : 2^k ≤ L) (hi : L < 2^(k+1))
    (b : Nat → Bool) (d : Nat) :
    ∃ T, ∀ t ≥ T, ∀ s < t, ∀ w,
      drivenL L b s % 2^w = drivenL L b t % 2^w → w+d ≤ k+t := by
  let D := d+1
  let H := D+2^(D+1)+2
  obtain ⟨E, _, U, short⟩ := late_edge_no_short_return (driven_late_edge lo hi b) D H
  refine ⟨H+E+U+1+resetAge D+(D+1)/2,fun t age s earlier w same => ?_⟩
  apply Classical.byContradiction
  intro insufficient
  have DH : D ≤ H := Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)
  have dFits : d ≤ k+t := by dsimp [D] at DH; omega
  have read (j : Nat) (deep : D ≤ j) : k+t-j < w := by dsimp [D] at deep; omega
  by_cases long : s+H<t
  · have aged : D+2^(D+1)+3+resetAge D+(D+1)/2 ≤ t := by
      change H+1+resetAge D+(D+1)/2 ≤ t
      omega
    obtain ⟨j,deep,shallow,bit⟩ := driven_black_witness lo hi b D t (by dsimp [D]; omega) aged
    have west := bit_past_top (drivenL_band_all_b b lo hi s).2 (i:=k+t-j) (by dsimp [H] at long; omega)
    rw [low_bit_eq same (read j deep),bit] at west
    contradiction
  · let h := t-s
    have ts : s+h=t := by dsimp [h]; omega
    have small : h ≤ H := by dsimp [h]; omega
    have positive : 0 < h := by dsimp [h]; omega
    apply short s (by omega) h small positive
    intro j lj rj
    let i := j.toNat
    have ij : (i:Int)=j := by dsimp [i]; omega
    have dI : D ≤ i := by omega
    have fits : i ≤ k+s := by omega
    rw [←ij, ←Int.natCast_add, ts,drivenEdge_nat _ _ _ _ _ (by omega),
      drivenEdge_nat _ _ _ _ _ fits, show k+t-(i+h)=k+s-i by omega]
    exact (low_bit_eq same (by have := read (i+h) (by omega); simpa only [show k+t-(i+h)=k+s-i by omega] using this)).symm

open Rule30DrivenLeftComplexity (seg drivenParity drivenL_mod_iff_parity_seg)

/-- For each fixed starting age, the shortest prefix containing a repeated
width-w factor of the joint parity and drive exceeds 2w by an unbounded
additive amount. Equal phases under periodic drive are a special case. -/
theorem driven_factor_repetition_deficit {L k : Nat} (lo : 2^k ≤ L) (hi : L < 2^(k+1))
    (b : Nat → Bool) (A D : Nat) :
    ∃ W, ∀ w ≥ W, ∀ s t, A ≤ s → s < t →
      (∀ i, i+1<w → b (s+i)=b (t+i)) →
      seg (drivenParity L b) s w = seg (drivenParity L b) t w →
      2*w+D ≤ (t-A)+w := by
  obtain ⟨T, late⟩ := driven_residue_deficit lo hi b (D+k+A)
  refine ⟨k+T+1,fun w width s t hA st align equal => ?_⟩
  have same := (drivenL_mod_iff_parity_seg L b s t w align).2 equal
  have top := drivenL_band_all_b b lo hi t
  have fit : k+t < w → False := by
    intro small
    have earlier := bit_past_top (drivenL_band_all_b b lo hi s).2 (i:=k+t) (by omega)
    rw [low_bit_eq same small,bit_at_top top.1 top.2] at earlier
    contradiction
  have topBound := Nat.le_of_not_gt fit
  have deficit := late t (by omega) s st w same
  omega

end Ruliology.CellularAutomata.Rule30DrivenEdgeRepetition
