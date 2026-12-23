module

public import Ruliology.CellularAutomata.Rule30MultipulseReturns
public import Ruliology.CellularAutomata.Rule30SecondReturnFamilies

/-!
# Exact `m`-th return failure ticks, consecutive-miss pivot criteria, and variable-gap chains

Establishes the exact `FirstFailure` tick for every rotation of `0^q 11` upon its `m`-th return
(`nth_return_exact`, `third_pulse_exact`), characterizes two consecutive return misses via single
pivot bits (`return_pivot`, `consecutive_misses_iff`), proves unbounded `log₂` degree and absence of
any bounded-modulus table for `pumped q = L true (L true (sample q 1))` (`pumped_degree`,
`pumped_no_table`, `pumped_unbounded`), and characterizes variable-gap paired-burst chains
(`paired_chain_iff`, `chain_failure_iff`, `cofinal_variable_gap`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30HigherReturnFamilies

open Rule30Jen Rule30MarkedGaps Rule30PeriodicRestartFamilies Rule30DoublePulseReturns
open Rule30MultipulseReturns Rule30SecondReturnFamilies
open Rule30DrivenRightCode (Agree)
open Rule30LateTwins (Top top_log2)
open Rule30PeriodTwoLadder (L orb orb_succ testBit_L rn)

set_option maxHeartbeats 1600000

theorem tick_agree (b : Bool) {x v n : Nat} (h : Agree (n+1) x.testBit v.testBit) :
    Agree n (L b x).testBit (L b v).testBit := by
  intro i hi
  rw [tick_bits,tick_bits]
  unfold tick
  rw [h (i+1) (by omega), h i (by omega)]
  cases i with
  | zero => rfl
  | succ j => simp only [east,h j (by omega)]

theorem tick_pivot (b : Bool) (i x v : Nat) (pre : Agree (i+1) x.testBit v.testBit) :
    ((L b x).testBit i ^^ (L b v).testBit i) = (x.testBit (i+1) ^^ v.testBit (i+1)) := by
  rw [tick_bits,tick_bits]
  unfold tick
  rw [pre i (by omega)]
  have e : east b x.testBit i = east b v.testBit i := by
    cases i with
    | zero => rfl
    | succ j => exact pre j (by omega)
  rw [e]
  cases x.testBit (i+1) <;> cases v.testBit (i+1) <;>
    cases (v.testBit i || east b v.testBit i) <;> rfl

theorem return_pivot (q i x v : Nat) (h : Agree (i+q+2) x.testBit v.testBit) :
    ((returnRow q x).testBit i ^^ (returnRow q v).testBit i) =
    (x.testBit (i+q+2) ^^ v.testBit (i+q+2)) := by
  have h1 := tick_agree true (n:=i+q+1) h
  have h2 := tick_agree true (n:=i+q) h1
  change ((Rule30SecondReturnFamilies.white _ q).testBit i ^^
    (Rule30SecondReturnFamilies.white _ q).testBit i) = _
  rw [white_pivot q i _ _ h2, tick_pivot true _ _ _ h1, tick_pivot true _ _ _ h]

/-- Lower-bit contribution `(returnRow q (x % 2^(i+q+2))).testBit i` to bit `i` of `returnRow q x`. -/
def pivotBit (q i x : Nat) := (returnRow q (x % 2^(i+q+2))).testBit i

theorem return_bit (q i x : Nat) : (returnRow q x).testBit i =
    (x.testBit (i+q+2) ^^ pivotBit q i x) := by
  let k := i+q+2
  have h := return_pivot q i x (x % 2^k) (by
    intro j hj
    rw [Nat.testBit_mod_two_pow]
    simp [k,hj])
  have off : (x % 2^k).testBit k = false :=
    Nat.testBit_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos _))
  change (_ ^^ pivotBit q i x) = (x.testBit k ^^ (x%2^k).testBit k) at h
  rw [off,Bool.xor_false] at h
  change (returnRow q x).testBit i = (x.testBit k ^^ pivotBit q i x)
  rw [← h]
  cases (returnRow q x).testBit i <;> cases pivotBit q i x <;> rfl

theorem consecutive_misses_iff (q n : Nat) :
    let x := sample q n
    (exits q n = false ∧ exits q (n+1) = false) ↔
      x.testBit 0 = false ∧ x.testBit 1 = false ∧
      x.testBit (q+2) = pivotBit q 0 x ∧ x.testBit (q+3) = pivotBit q 1 x := by
  intro x
  change ((_ || _) = false ∧ ((returnRow q x).testBit 0 ||
    (returnRow q x).testBit 1) = false) ↔ _
  rw [Bool.or_eq_false_iff,Bool.or_eq_false_iff,return_bit q 0 x,return_bit q 1 x]
  have eq (a b : Bool) : (a ^^ b) = false ↔ a = b := by cases a <;> cases b <;> decide
  simp only [Nat.zero_add,show 1+q+2=q+3 by omega,eq]
  exact and_assoc

/-- Exact `FirstFailure` tick of rotation `r` of `0^q 11` when the `m`-th return is the first to exit. -/
def whenHit (q m r : Nat) :=
  if q = 0 then 1 else if r % (q+2) = q+1 then 0 else
    q - r % (q+2) + (m*(q+2) + if (sample q m).testBit 0 then 0 else 1)

theorem nth_return_exact {q m : Nat} (_hm : 1 ≤ m) (hit : exits q m = true)
    (pre : ∀ k, k < m → exits q k = false) (r : Nat) :
    FirstFailure (double q r) (whenHit q m r) := by
  by_cases z : q = 0
  · subst q
    exact double_all_black r
  have pos : 0 < q := by omega
  have rot := double_rotations pos r
  rw [whenHit,ite_eq_right z]
  split
  · next h => exact rot.1 h
  · next h =>
    have := Nat.mod_lt r (show 0 < q+2 by omega)
    exact (rot.2 (by omega) _).2 (burst_first pos hit pre)

/-- Gap `q` misses its first return (`exits q 1 = false`) and exits on its second return (`exits q 2 = true`). -/
def Genuine (q : Nat) := exits q 1 = false ∧ exits q 2 = true

theorem third_pulse_exact {q : Nat} (miss : exits q 1 = false) (hit : exits q 2 = true)
    (r : Nat) : FirstFailure (double q r)
      (if r % (q+2) = q+1 then 0 else
        q - r % (q+2) + (2*(q+2) + if (sample q 2).testBit 0 then 0 else 1)) := by
  have ne : q ≠ 0 := by intro e; subst q; contradiction
  have f := nth_return_exact (by decide : 1 ≤ 2) hit (fun k hk => by
    obtain rfl | rfl : k=0 ∨ k=1 := by omega
    · simp [exits,sample]
    · exact miss) r
  simpa only [whenHit,ite_eq_right ne] using f

/-- Left-half state `L true (L true (sample q 1))` immediately after the second black pair following gap `q`. -/
def pumped (q : Nat) := L true (L true (sample q 1))

theorem pumped_degree (q : Nat) : (pumped q).log2 = q+3 := by
  have h : Top (sample q 1) (q+1) := by simpa using sample_top q 0
  exact (top_iff_log (top_step (top_step h true).1 true).1).2

theorem pumped_no_table {a p : Nat} (hp : 0 < p) (f : Nat → Nat) :
    ¬ ∀ q, a ≤ q → q ≤ a+p → pumped q = f (q%p) := by
  intro tab
  have h := tab (a+p) (by omega) (by omega)
  rw [Nat.add_mod_right, ← tab a (by omega) (by omega)] at h
  have e := congrArg Nat.log2 h
  rw [pumped_degree,pumped_degree] at e
  omega

theorem pumped_unbounded (B : Nat) : B < pumped B := by
  have nz : pumped B ≠ 0 := pump_nonzero _
  have a := (Nat.log2_eq_iff nz).1 (pumped_degree B)
  exact Nat.lt_of_lt_of_le (Nat.lt_trans (by omega : B < B+3) Nat.lt_two_pow_self) a.1

private theorem hole (q : Nat) (b : Bool) : (L b (sample q 1)).testBit q = false := by
  rw [testBit_L, (top_two_first q).1, (top_two_first q).2]
  simp

private theorem below (k : Nat) : (sample (k+2) 1).testBit k = decide (k%2=0) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hz : (sample (k+2) 1).testBit (k+1) = false := by
      rw [row_next (k+1)]
      exact hole _ _
    rw [show k+1+2=k+2+1 by omega, row_next, testBit_L, rn,
      (top_two_first (k+2)).1,hz,ih]
    by_cases h : k%2=0
    · simp [h,show (k+1)%2≠0 by omega]
    · simp [h,show (k+1)%2=0 by omega]

theorem pumped_pivots (q : Nat) (hq : 2 ≤ q) :
    (pumped q).testBit q = decide (q%2=0) ∧ (pumped q).testBit (q+1) = false := by
  have h : Top (sample q 1) (q+1) := by simpa using sample_top q 0
  have hs := top_step h true
  constructor
  · obtain ⟨k,rfl⟩ : ∃ k, q=k+2 := ⟨q-2,by omega⟩
    have hz : (sample (k+2) 1).testBit (k+1) = false := by
      rw [row_next (k+1)]
      exact hole _ _
    rw [pumped, testBit_L, hs.2, hole, rn, testBit_L, rn,
      (top_two_first (k+2)).1, hz, below, Nat.add_mod_right]
    cases decide (k%2=0) <;> rfl
  · rw [pumped,testBit_L,hs.1.1,hs.2]
    simp

/-- White-gap evolution `white (pumped q % 2^n) q` of the low `n` bits of `pumped q`. -/
def truncated (q n : Nat) := white (pumped q % 2^n) q

theorem diagonal_iff (q : Nat) (hq : 2 ≤ q) :
    Genuine q ↔ (sample q 1).testBit 0 = false ∧ (sample q 1).testBit 1 = false ∧
      ((truncated q q).testBit 0 ≠ decide (q%2=0) ∨
        (truncated q (q+1)).testBit 1 = true) := by
  have eq := second_miss_iff_prefix_tests q
  change exits q 2 = false ↔ (pumped q).testBit q = (truncated q q).testBit 0 ∧
    (pumped q).testBit (q+1) = (truncated q (q+1)).testBit 1 at eq
  rw [(pumped_pivots q hq).1,(pumped_pivots q hq).2] at eq
  unfold Genuine
  rw [show exits q 1 = false ↔ _ from Bool.or_eq_false_iff,
    ← Bool.not_eq_false,eq,and_assoc]
  cases (truncated q q).testBit 0 <;> cases (truncated q (q+1)).testBit 1 <;>
    cases decide (q%2=0) <;> simp

/-- Iterated `m`-fold application of `returnRow q` starting from left-half state `x`. -/
def Sweep (q : Nat) : Nat → Nat → Nat
  | 0, x => x
  | m+1, x => returnRow q (Sweep q m x)

theorem sweep_sample (q m : Nat) : Sweep q m 0 = sample q m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Sweep,ih,sample]

theorem sweep_pivot (q m i x v : Nat)
    (pre : Agree (i+m*(q+2)) x.testBit v.testBit) :
    ((Sweep q m x).testBit i ^^ (Sweep q m v).testBit i) =
      (x.testBit (i+m*(q+2)) ^^ v.testBit (i+m*(q+2))) := by
  induction m generalizing i with
  | zero => simp [Sweep]
  | succ m ih =>
    rw [Nat.succ_mul,show i+(m*(q+2)+(q+2)) = i+q+2+m*(q+2) by omega] at pre ⊢
    have h : Agree (i+q+2) (Sweep q m x).testBit (Sweep q m v).testBit := by
      intro j hj
      have e := ih j (fun k hk => pre k (by omega))
      rw [pre _ (by omega),Bool.xor_self] at e
      cases a : (Sweep q m x).testBit j <;> cases b : (Sweep q m v).testBit j <;> simp_all only <;> contradiction
    rw [Sweep,Sweep,return_pivot _ _ _ _ h,ih _ pre]

theorem sweep_read (q m i x : Nat) :
    let k := i+m*(q+2)
    (Sweep q m x).testBit i = (x.testBit k ^^ (Sweep q m (x % 2^k)).testBit i) := by
  intro k
  have h := sweep_pivot q m i x (x % 2^k) (by
    intro j hj
    rw [Nat.testBit_mod_two_pow]
    simp [k,hj])
  have off : (x % 2^k).testBit k = false :=
    Nat.testBit_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos _))
  change (_ ^^ (Sweep q m (x % 2^k)).testBit i) = (x.testBit k ^^ (x % 2^k).testBit k) at h
  rw [off,Bool.xor_false] at h
  rw [← h]
  cases (Sweep q m x).testBit i <;> cases (Sweep q m (x%2^k)).testBit i <;> rfl

/-- Driver `c` places a black pair followed by a white cell at ticks `t, t + 1, t + 2`. -/
def PairAt (c : Nat → Bool) (t : Nat) :=
  c t = true ∧ c (t+1) = true ∧ c (t+2) = false

/-- Driver `c` realizes a sequence of black pairs separated by positive white gaps `qs` starting at tick `t`. -/
def Aligned (c : Nat → Bool) (t : Nat) : List Nat → Prop
  | [] => PairAt c t
  | q::qs => PairAt c t ∧ 0 < q ∧ (∀ i < q, c (t+2+i) = false) ∧ Aligned c (t+2+q) qs

/-- Total tick length of a paired-burst chain with gap list `qs`, ending at the final black pair. -/
def span : List Nat → Nat
  | [] => 2
  | q::qs => 2+q+span qs

/-- Left-half state `x` has low two bits clear at every black pair along the gap sequence `qs`. -/
def Pass (x : Nat) : List Nat → Prop
  | [] => x%4 = 0
  | q::qs => x%4 = 0 ∧ Pass (returnRow q x) qs

theorem low_iff (x : Nat) : x%4=0 ↔ x.testBit 0=false ∧ x.testBit 1=false := by
  have rem : x%4 < 4 := Nat.mod_lt _ (by decide)
  have atBit (i : Nat) (hi : i<2) : (x%4).testBit i = x.testBit i := by
    change (x%2^2).testBit i = x.testBit i
    rw [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
  rw [← atBit 0 (by decide),← atBit 1 (by decide)]
  generalize x%4 = y at *
  obtain rfl | rfl | rfl | rfl : y=0 ∨ y=1 ∨ y=2 ∨ y=3 := by omega
  all_goals decide

theorem pair_iff {c t} (h : PairAt c t) :
    (¬ Failed c t ∧ ¬ Failed c (t+1)) ↔ orb c 0 t % 4 = 0 := by
  rw [fail_bits,fail_bits,orb_succ,testBit_L,low_iff,h.1,h.2.1,h.2.2]
  simp [rn]

theorem paired_chain_iff {c t qs} (h : Aligned c t qs) :
    (∀ j, t ≤ j → j < t + span qs → ¬ Failed c j) ↔ Pass (orb c 0 t) qs := by
  induction qs generalizing t with
  | nil =>
    rw [span,Pass,← pair_iff h]
    constructor
    · exact fun ok => ⟨ok _ (by omega) (by omega),ok _ (by omega) (by omega)⟩
    · intro ok j lo hi
      obtain rfl | rfl : j=t ∨ j=t+1 := by omega
      · exact ok.1
      · exact ok.2
  | cons q qs ih =>
    obtain ⟨p,_,gap,more⟩ := h
    have eq : orb c 0 (t+2+q) = returnRow q (orb c 0 t) := by
      rw [advance c (fun _ => false) 0 (t+2) q gap,orb_succ,orb_succ,p.1,p.2.1]
      rfl
    rw [span,Pass,← pair_iff p,← eq,← ih more]
    constructor
    · intro ok
      refine ⟨⟨ok _ (by omega) (by omega),ok _ (by omega) (by omega)⟩,?_⟩
      exact fun j lo hi => ok j (by omega) (by omega)
    · rintro ⟨⟨a,b⟩,rest⟩ j lo hi
      by_cases e : t+2+q ≤ j
      · exact rest j e (by omega)
      by_cases e' : t+2 ≤ j
      · have off := gap (j-(t+2)) (by omega)
        rw [show t+2+(j-(t+2))=j by omega] at off
        exact fun bad => Bool.noConfusion (off.symm.trans bad.1)
      obtain rfl | rfl : j=t ∨ j=t+1 := by omega
      · exact a
      · exact b

theorem chain_failure_iff {c qs} (h : Aligned c 0 qs) :
    (∃ j < span qs, FirstFailure c j) ↔ ¬ Pass 0 qs := by
  have e := paired_chain_iff h
  rw [Nat.zero_add] at e
  change _ ↔ Pass 0 qs at e
  constructor
  · rintro ⟨j,lt,bad,_⟩ ok
    exact e.mpr ok j (by omega) lt bad
  · intro nope
    have someBad : ∃ j, j < span qs ∧ Failed c j := by
      apply Classical.byContradiction
      intro none
      exact nope (e.mp (fun j _ lt bad => none ⟨j,lt,bad⟩))
    obtain ⟨j,⟨lt,bad⟩,least⟩ := Rule30DrivenLeft.exists_least_nat someBad
    exact ⟨j,lt,bad,fun i hi u => least i hi ⟨by omega,u⟩⟩

theorem two_bursts {c q} (h : Aligned c 0 [q]) :
    (∃ j < q+4, FirstFailure c j) ↔ sample q 1 % 4 ≠ 0 := by
  have e := chain_failure_iff h
  rw [span,span,show 2+q+2=q+4 by omega,Pass,Pass] at e
  rw [e,sample,sample]
  omega

theorem three_bursts {c q r} (h : Aligned c 0 [q,r]) :
    (∃ j < q+r+6, FirstFailure c j) ↔
      sample q 1 % 4 ≠ 0 ∨ white (pumped q) r % 4 ≠ 0 := by
  have e := chain_failure_iff h
  rw [span,span,span,show 2+q+(2+r+2)=q+r+6 by omega,Pass,Pass,Pass] at e
  change _ ↔ ¬ (0%4=0 ∧ sample q 1%4=0 ∧ white (pumped q) r%4=0) at e
  rw [e]
  omega

theorem pump_is_not_enough (c : Nat → Bool) (h : Aligned c 0 [11,3]) :
    pumped 11 % 4 ≠ 0 ∧ ¬ ∃ j < 11+3+6, FirstFailure c j := by
  rw [three_bursts h]
  decide +kernel

theorem second_gap_window (q B : Nat) :
    ∃ r, B < r ∧ r ≤ 2*B+q+5 ∧ (white (pumped q) r).testBit 0 = true := by
  have edge := top_orb (top_log2 (Y:=pumped q) (pump_nonzero _)) (fun _ => false) (B+1)
  obtain ⟨r,lo,hi,b⟩ := black_reaches_wall _ _ _ edge.1
  rw [pumped_degree] at hi
  exact ⟨r,lo,by omega,b⟩

theorem cofinal_variable_gap {q : Nat} (miss : exits q 1 = false) (B : Nat) :
    ∃ r, B < r ∧ r ≤ 2*B+q+5 ∧ ∀ c, Aligned c 0 [q,r] →
      FirstFailure c (q+r+4) := by
  obtain ⟨r,lo,hi,on⟩ := second_gap_window q B
  refine ⟨r,lo,hi,?_⟩
  intro c h
  obtain ⟨a,pos,gap,b,pos',gap',last⟩ := h
  have first : Aligned c 0 [q] := ⟨a,pos,gap,b⟩
  have e : orb c 0 (0+2+q) = sample q 1 := by
    rw [advance c (fun _ => false) 0 (0+2) q gap,orb_succ,orb_succ,a.1,a.2.1]
    rfl
  have f : orb c 0 (0+2+q+2+r) = white (pumped q) r := by
    rw [advance c (fun _ => false) 0 (0+2+q+2) r gap',orb_succ,orb_succ,b.1,b.2.1,e]
    rfl
  rw [show q+r+4=0+2+q+2+r by omega]
  constructor
  · rw [fail_bits,f]
    exact ⟨last.1,on.trans last.2.1.symm⟩
  · intro i lt bad
    by_cases early : i < q+4
    · have pass := (paired_chain_iff first).2
        (show Pass 0 [q] from ⟨rfl,(low_iff _).2 (Bool.or_eq_false_iff.mp miss)⟩)
      exact pass i (by omega) (by simp only [span]; omega) bad
    have off := gap' (i-(0+2+q+2)) (by omega)
    rw [show 0+2+q+2+(i-(0+2+q+2))=i by omega] at off
    exact Bool.noConfusion (off.symm.trans bad.1)

/-- Low five-bit pattern `00011` (`bits 0..2 = 0`, `bits 3..4 = 1`) under which `L false (L true (L true x)) = L false (L false (L false x))`. -/
def resets (x : Nat) :=
  x.testBit 0 = false ∧ x.testBit 1 = false ∧ x.testBit 2 = false ∧
    x.testBit 3 = true ∧ x.testBit 4 = true

private theorem unaffected (x i : Nat) :
    (L false (L true (L true x))).testBit (i+3) =
    (L false (L false (L false x))).testBit (i+3) := by
  simp only [testBit_L,rn]

theorem reset_iff (x : Nat) (a : x.testBit 0 = false) (b : x.testBit 1 = false) :
    L false (L true (L true x)) = L false (L false (L false x)) ↔ resets x := by
  let u := L false (L true (L true x))
  let v := L false (L false (L false x))
  have cut : u = v ↔ u.testBit 0 = v.testBit 0 ∧ u.testBit 1 = v.testBit 1 ∧
      u.testBit 2 = v.testBit 2 := by
    constructor
    · intro h
      rw [h]
      simp
    · rintro ⟨z,o,t⟩
      apply Nat.eq_of_testBit_eq
      intro i
      match i with
      | 0 => exact z
      | 1 => exact o
      | 2 => exact t
      | i+3 => exact unaffected x i
  rw [cut]
  simp only [u,v,resets,testBit_L,rn,Nat.reduceAdd,a,b]
  cases x.testBit 2 <;> cases x.testBit 3 <;> cases x.testBit 4 <;>
    cases x.testBit 5 <;> decide

theorem reset_return {x r : Nat} (h : resets x) (hr : 0 < r) :
    returnRow r x = white x (r+2) := by
  obtain ⟨j,rfl⟩ : ∃ j, r=j+1 := ⟨r-1,by omega⟩
  change white (L true (L true x)) (j+1) = _
  rw [white_first, (reset_iff x h.1 h.2.1).2 h,
    white_first x,white_first (L false x),white_first (L false (L false x))]

theorem reset_sample {q r : Nat} (h : resets (sample q 1)) (hr : 0 < r) :
    returnRow r (sample q 1) = sample (q+r+2) 1 := by
  rw [reset_return h hr,first_return,first_return,show q+r+2=q+(r+2) by omega,
    advance (fun _ => false) (fun _ => false) 3 q (r+2) (fun _ _ => rfl)]
  rfl

theorem reset_diagonal_iff {q : Nat} (h : resets (sample q 1)) :
    Genuine q ↔ exits (2*q+2) 1 = true := by
  have pos : 0 < q := by
    by_cases z : q=0
    · subst q
      have f := h.1
      contradiction
    omega
  have miss : exits q 1 = false := Bool.or_eq_false_iff.mpr ⟨h.1,h.2.1⟩
  have eq : sample q 2 = sample (2*q+2) 1 := by
    rw [show 2*q+2=q+q+2 by omega]
    exact reset_sample h pos
  simp only [Genuine,miss, true_and]
  unfold exits
  rw [eq]

theorem cofinal_second_return_escapes_of_correlation
    (N : Nat) (hc : ∀ A : Nat, N ≤ A → ∃ q, A ≤ q ∧ q < 2*A ∧
      resets (sample q 1) ∧ exits (2*q+2) 1 = true) (B : Nat) :
    ∃ q, B < q ∧ q < 2 * max N (B+1) ∧ exits q 1 = false ∧ exits q 2 = true := by
  obtain ⟨q,lo,hi,h,b⟩ := hc (max N (B+1)) (by omega)
  exact ⟨q,by omega,hi,(reset_diagonal_iff h).2 b⟩

end Ruliology.CellularAutomata.Rule30HigherReturnFamilies
