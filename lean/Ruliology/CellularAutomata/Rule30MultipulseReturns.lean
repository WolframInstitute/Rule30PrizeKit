module

public import Ruliology.CellularAutomata.Rule30DoublePulseReturns
public import Ruliology.CellularAutomata.Rule30ZeroBoundary
public import Ruliology.CellularAutomata.Rule30LateTwins

/-!
# Multi-pulse white-restart returns, degree growth, and `0^q 1^r` block classification

For the packed white-left restart `orb c 0 t` of `Rule30PeriodTwoLadder`:
* `nu_step_white` proves unit-speed decrease `nu (L false x) = nu x - 1` of the least nonzero bit index `nu x` on a white step when bit `0` is `false`, and `double_black_low_bits` gives the exact low two bits of `L true (L true x)` when the low two bits of `x` are `false`;
* `sample_top` and `degree_returns` give the exact `log₂` degree `(q + 2) * n - 1` of the `n`-th `0^q 11` return state `sample q n` (reusing `Rule30LateTwins.Top` and `Rule30ZeroBoundary.stripe`);
* `all_rotations_first_block_iff`, `long_block_all_rotations` (`r ≥ q + 3`), `all_rotations_eventually_iff`, and `cofinal_all_lengths` classify first-block and eventual `FirstFailure` across all rotations of `0^q 1^r` for `r ≥ 3`.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30MultipulseReturns
open Rule30Jen Rule30MarkedGaps Rule30PeriodicRestartFamilies Rule30DoublePulseReturns
open Rule30ZeroBoundary (stripe stripe_succ stripe_even)
open Rule30LateTwins (Top top_log2)
open Rule30PeriodTwoLadder (L rn orb orb_succ testBit_L)

def ground (b : Bool) (i : Nat) := b && stripe i
def rightGround (b : Bool) : Nat → Bool
  | 0 => b
  | i+1 => ground b i

theorem steady (b : Bool) (i : Nat) :
    (ground b (i+1) ^^ (ground b i || rightGround b i)) = ground b i := by
  cases i with
  | zero => cases b <;> rfl
  | succ i =>
    simp only [ground, rightGround, stripe_succ]
    cases b <;> cases stripe i <;> rfl
def Front (b : Bool) (x k : Nat) : Prop :=
  x.testBit k ≠ ground b k ∧ ∀ i, i < k → x.testBit i = ground b i

theorem front_unique {b x i j} (a : Front b x i) (c : Front b x j) : i = j := by
  by_cases h : i < j
  · exact False.elim (a.1 (c.2 i h))
  by_cases h' : j < i
  · exact False.elim (c.1 (a.2 j h'))
  omega

theorem front_step {b x k} (h : Front b x (k+1)) : Front b (L b x) k := by
  have right (i : Nat) (hi : i ≤ k) : rn b x i = rightGround b i := by
    cases i with
    | zero => rfl
    | succ i => exact h.2 i (by omega)
  constructor
  · rw [testBit_L, h.2 k (by omega), right k (by omega)]
    intro eq
    exact h.1 (Bool.xor_left_inj.mp (eq.trans (steady b k).symm))
  · intro i hi
    rw [testBit_L, h.2 (i+1) (by omega), h.2 i (by omega), right i (by omega), steady]

theorem front_at {b x k} (h : Front b x k) (t : Nat) (ht : t ≤ k) :
    Front b (orb (fun _ => b) x t) (k-t) := by
  induction t with
  | zero => simpa [orb] using h
  | succ t ih =>
    have prev := ih (by omega)
    rw [show k-t = (k-(t+1))+1 by omega] at prev
    exact front_step prev

theorem wall_first {b x k} (h : Front b x k) :
    (orb (fun _ => b) x k).testBit 0 = true ∧
    ∀ t, t < k → (orb (fun _ => b) x t).testBit 0 = false := by
  have atK := (front_at h k (by omega)).1
  rw [Nat.sub_self] at atK
  have g : ground b 0 = false := by cases b <;> rfl
  rw [g] at atK
  exact ⟨(by cases e : (orb (fun _ => b) x k).testBit 0 <;> simp_all),fun t ht =>
    ((front_at h t (by omega)).2 0 (by omega)).trans g⟩

theorem front_exists {b x} (hit : ∃ i, x.testBit i ≠ ground b i) : ∃ i, Front b x i := by
  obtain ⟨i,a,lo⟩ := Rule30DrivenLeft.exists_least_nat hit
  exact ⟨i,a,fun j hj => Classical.not_not.mp (lo j hj)⟩

theorem zero_front_exists {x : Nat} (hx : x ≠ 0) : ∃ i, Front false x i :=
  front_exists ⟨x.log2,by simp [ground,Nat.testBit_log2 hx]⟩

noncomputable def nu (x : Nat) := if h : x = 0 then 0 else (zero_front_exists h).choose

theorem nu_front {x : Nat} (hx : x ≠ 0) : Front false x (nu x) := by
  simpa [nu,hx] using (zero_front_exists hx).choose_spec

theorem front_nonzero {x k : Nat} (h : Front false x k) : x ≠ 0 := by
  intro e
  have bad := h.1
  simp [e,ground] at bad

theorem nu_step_white {x : Nat} (hx : 0 < x) (even : x.testBit 0 = false) :
    nu (L false x) = nu x - 1 := by
  have h := nu_front (Nat.ne_of_gt hx)
  cases e : nu x with
  | zero =>
    rw [e] at h
    exact False.elim (h.1 (by simpa [ground] using even))
  | succ k =>
    rw [e] at h
    exact front_unique (nu_front (front_nonzero (front_step h))) (front_step h)

theorem zero_front_first_hit {x : Nat} (hx : 0 < x) :
    (orb (fun _ => false) x (nu x)).testBit 0 = true ∧
    ∀ t, t < nu x → (orb (fun _ => false) x t).testBit 0 = false :=
  wall_first (nu_front (Nat.ne_of_gt hx))

theorem double_black_low_bits {x : Nat} (h0 : x.testBit 0 = false) (h1 : x.testBit 1 = false) :
    (L true (L true x)).testBit 0 = !x.testBit 2 ∧
    (L true (L true x)).testBit 1 = (x.testBit 3 ^^ x.testBit 2 ^^ true) := by
  simp only [testBit_L, rn, Nat.reduceAdd, h0, h1]
  cases x.testBit 2 <;> cases x.testBit 3 <;> decide

theorem top_step {x d : Nat} (h : Top x d) (b : Bool) :
    Top (L b x) (d+1) ∧ (L b x).testBit d = true := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [testBit_L, h.2 _ (by omega), h.2 _ (by omega)]
    simp [rn,h.1]
  · intro i hi
    cases i with
    | zero => omega
    | succ i => rw [testBit_L, h.2 _ (by omega), h.2 _ (by omega)]; simp only [rn,h.2 i (by omega)]; rfl
  · rw [testBit_L, h.2 _ (by omega), h.1]; simp

theorem top_iff_log {x d : Nat} (h : Top x d) : x ≠ 0 ∧ x.log2 = d := by
  have hx : x ≠ 0 := by intro e; have a := h.1; simp [e] at a
  refine ⟨hx,(Nat.log2_eq_iff hx).2 ⟨?_,Nat.lt_pow_two_of_testBit x (fun i hi => h.2 i (by omega))⟩⟩
  exact Nat.le_of_not_gt (fun f => by have a := Nat.testBit_lt_two_pow f; rw [h.1] at a; contradiction)

theorem pump_nonzero (x : Nat) : L true (L true x) ≠ 0 := by
  by_cases e : x = 0
  · subst x; decide
  exact (top_iff_log (top_step (top_step (top_log2 e) true).1 true).1).1

theorem top_orb {x d : Nat} (h : Top x d) (c : Nat → Bool) (t : Nat) :
    Top (orb c x t) (d+t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact (top_step ih _).1

theorem sample_top (q n : Nat) : Top (sample q (n+1)) ((n+1)*(q+2)-1) := by
  induction n with
  | zero =>
    rw [first_return]
    have h : Top 3 1 := top_log2 (by decide : 3 ≠ 0)
    simpa [Nat.add_comm,Nat.add_left_comm] using top_orb h (fun _ => false) q
  | succ n ih =>
    have h := top_orb (top_step (top_step ih true).1 true).1 (fun _ => false) q
    change Top _ _ at h
    rw [Nat.succ_mul (n+1)]
    have hp := Nat.mul_le_mul_right (q+2) (show 1 ≤ n+1 by omega)
    simp only [Nat.one_mul] at hp
    rwa [show (n+1)*(q+2)-1+1+1+q = (n+1)*(q+2)+(q+2)-1 by omega] at h

theorem degree_returns (q n : Nat) (hn : 0 < n) :
    (sample q n).log2 = (q+2)*n-1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simpa only [Nat.mul_comm] using (top_iff_log (sample_top q k)).2

theorem first_pair_window (B : Nat) : ∃ q, B < q ∧ q ≤ 2*B+1 ∧ exits q 1 = true := by
  let t := B+1
  let x := orb (fun _ => false) 3 t
  have h3 : Top 3 1 := top_log2 (by decide : 3 ≠ 0)
  have pair := top_step (top_orb h3 (fun _ => false) B) false
  have on : x.testBit (B+1) = true := by simpa [x,t,orb_succ,Nat.add_comm] using pair.2
  have hx : x ≠ 0 := fun e => by simp [e] at on
  have f := nu_front hx
  have small : nu x ≤ B+1 := by
    apply Nat.le_of_not_gt; intro gt
    have z := f.2 (B+1) gt
    simp [ground,on] at z
  let dt := nu x - 1
  have atD := front_at f dt (by dsimp [dt]; omega)
  have state : sample (t+dt) 1 = orb (fun _ => false) x dt := by
    rw [first_return, advance (fun _ => false) (fun _ => false) 3 t dt (fun _ _ => rfl)]
  refine ⟨t+dt,by dsimp [t]; omega,by dsimp [t,dt]; omega,?_⟩
  rw [exits,state]
  have bad := atD.1
  have r : nu x-dt = 0 ∨ nu x-dt = 1 := by dsimp [dt]; omega
  rcases r with e | e <;> rw [e] at bad <;> simp [ground] at bad <;> simp [bad]

theorem stripe_exists (x : Nat) : ∃ k, Front true x k := by
  apply front_exists
  refine ⟨2*x+1,?_⟩
  have hi : x < 2^(2*x+1) := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by decide) (show x ≤ 2*x+1 by omega))
  have hs : stripe (2*x+1) = true := by
    rw [stripe_succ, stripe_even (by omega)]; rfl
  simp [Nat.testBit_lt_two_pow hi, ground, hs]

noncomputable def stripeDistance (x : Nat) := (stripe_exists x).choose
theorem stripe_front (x : Nat) : Front true x (stripeDistance x) := (stripe_exists x).choose_spec

def block (q r phase t : Nat) := decide (q ≤ (phase % (q+r) + t) % (q+r))

theorem simple_phases (q r phase : Nat) (hr : 3 ≤ r) (other : q = 0 ∨ phase % (q+r)+2 ≠ q+r) :
    FirstFailure (block q r phase)
      (if q = 0 then 1 else if phase % (q+r) ≤ q then q - phase % (q+r) + 1
       else if phase % (q+r)+1 = q+r then 0 else 1) := by
  by_cases z : q = 0
  · subst q; simp only [ite_true]; exact zero_then_three (a := 0) (by omega)
      (by simp [block]) (by simp [block]) (by simp [block])
  rw [ite_eq_right z]
  let j := phase % (q+r)
  have hj : j < q+r := Nat.mod_lt _ (by omega)
  have inside (t : Nat) (h : j+t < q+r) : block q r phase t = decide (q ≤ j+t) := by
    change decide (q ≤ (j+t)%(q+r)) = _
    rw [Nat.mod_eq_of_lt h]
  by_cases leading : j ≤ q
  · rw [ite_eq_left leading]
    apply zero_then_three
    · intro i hi; rw [inside i (by omega)]; exact decide_eq_false (by omega)
    · rw [inside _ (by omega)]; exact decide_eq_true (by omega)
    · rw [inside _ (by omega)]; exact decide_eq_true (by omega)
    · rw [inside _ (by omega)]; exact decide_eq_true (by omega)
  rw [ite_eq_right leading]
  by_cases last : j+1 = q+r
  · rw [ite_eq_left last]
    apply zero_then_ten (a := 0) (by omega)
    · rw [inside _ (by omega)]; exact decide_eq_true (by omega)
    · change decide (q ≤ (j+1)%(q+r)) = false
      simp [last,z]
  rw [ite_eq_right last]
  have e : j+2 ≠ q+r := other.resolve_left z
  apply zero_then_three (a := 0) (by omega)
  all_goals rw [inside _ (by omega)]; exact decide_eq_true (by omega)

def Pulse (c : Nat → Bool) (a r : Nat) : Prop :=
  (∀ i, i < r → c (a+i) = true) ∧ c (a+r) = false

theorem pulse_test {c a r k} (positive : 0 < r) (p : Pulse c a r)
    (pre : ∀ t, t < a → ¬Failed c t) (f : Front true (orb c 0 a) k) :
    (k ≠ r-1 → FirstFailure c (a + min k (r-1))) ∧
    (k = r-1 → ∀ t, t < a+r → ¬Failed c t) := by
  have row (i : Nat) (hi : i ≤ r) :
      orb c 0 (a+i) = orb (fun _ => true) (orb c 0 a) i :=
    advance c (fun _ => true) 0 a i (fun j hj => p.1 j (by omega))
  have mid (i : Nat) (hi : i+1 < r) :
      Failed c (a+i) ↔ (orb (fun _ => true) (orb c 0 a) i).testBit 0 = true := by
    rw [fail_bits,p.1 i (by omega),row i (by omega),Nat.add_assoc,p.1 _ hi]
    simp
  have last : Failed c (a+(r-1)) ↔
      (orb (fun _ => true) (orb c 0 a) (r-1)).testBit 0 = false := by
    rw [fail_bits,p.1 _ (by omega),row _ (by omega),show a+(r-1)+1=a+r by omega,p.2]
    simp
  have wall := wall_first f
  have before (t : Nat) (ht : t < a + min k (r-1)) : ¬Failed c t := by
    by_cases h : t < a
    · exact pre t h
    have i : a+(t-a)=t := by omega
    rw [← i,mid _ (by omega),wall.2 _ (by omega)]; decide
  constructor
  · intro ne
    refine ⟨?_,before⟩
    by_cases small : k < r-1
    · rw [Nat.min_eq_left (by omega),mid _ (by omega)]; exact wall.1
    · rw [Nat.min_eq_right (by omega),last]; exact wall.2 _ (by omega)
  · rintro rfl t ht
    by_cases h : t < a + min (r-1) (r-1)
    · exact before t h
    have e : t = a+(r-1) := by omega
    rw [e,last,wall.1]; decide

theorem two_suffix {q r phase : Nat} (hq : 0 < q) (hr : 3 ≤ r)
    (j : phase % (q+r)+2 = q+r) :
    (∀ t, t < q+2 → ¬Failed (block q r phase) t) ∧
    orb (block q r phase) 0 (q+2) = sample q 1 ∧
    Pulse (block q r phase) (q+2) r := by
  let c := block q r phase
  have h0 : c 0 = true := by
    change decide (q ≤ (phase%(q+r)+0)%(q+r)) = true
    rw [Nat.mod_eq_of_lt (by omega)]; exact decide_eq_true (by omega)
  have h1 : c 1 = true := by
    change decide (q ≤ (phase%(q+r)+1)%(q+r)) = true
    rw [Nat.mod_eq_of_lt (by omega)]; exact decide_eq_true (by omega)
  have shift (i : Nat) : c (2+i) = decide (q ≤ i%(q+r)) := by
    change decide (q ≤ (phase%(q+r)+(2+i))%(q+r)) = _
    rw [← Nat.add_assoc,j,Nat.add_mod_left]
  have white (i : Nat) (hi : i < q) : c (2+i) = false := by
    rw [shift,Nat.mod_eq_of_lt (by omega)]; exact decide_eq_false (by omega)
  have h2 : c 2 = false := white 0 hq
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht bad
    change Failed c t at bad
    rw [fail_bits] at bad
    match t with
    | 0 => have e := bad.2; rw [h1] at e; exact (by decide : (0 : Nat).testBit 0 ≠ true) e
    | 1 => have e := bad.2; rw [h2,orb_succ,h0] at e; exact (by decide : (L true 0).testBit 0 ≠ false) e
    | n+2 => have off := white n (by omega); rw [Nat.add_comm] at off
             exact Bool.noConfusion (off.symm.trans bad.1)
  · change orb c 0 (q+2) = _
    rw [Nat.add_comm q 2,advance c (fun _ => false) 0 2 q white,first_return]
    rw [show orb c 0 2 = 3 by rw [orb_succ,orb_succ,h1,h0]; exact (by decide : L true (L true 0) = 3)]
  · intro i hi
    change c (q+2+i) = true
    rw [show q+2+i=2+(q+i) by omega,shift,Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_true (by omega)
  · change c (q+2+r) = false
    simp [show q+2+r=2+(q+r) by omega,shift,Nat.ne_of_gt hq]

theorem exceptional_phase_test {q r phase : Nat} (hq : 0 < q) (hr : 3 ≤ r)
    (j : phase % (q+r)+2 = q+r) :
    let k := stripeDistance (sample q 1)
    (k ≠ r-1 → FirstFailure (block q r phase) (q+2+min k (r-1))) ∧
    (k = r-1 → ∀ t, t < q+2+r → ¬Failed (block q r phase) t) := by
  obtain ⟨pre,row,p⟩ := two_suffix hq hr j
  exact pulse_test (by omega) p pre (row ▸ stripe_front _)

theorem block_rotations {q r : Nat} (hr : 3 ≤ r)
    (good : q = 0 ∨ stripeDistance (sample q 1) ≠ r-1) (phase : Nat) :
    ∃ t, t < q+2+r ∧ FirstFailure (block q r phase) t := by
  by_cases h : q = 0 ∨ phase % (q+r)+2 ≠ q+r
  · exact ⟨_,by split <;> (try split) <;> (try split) <;> omega,simple_phases q r phase hr h⟩
  · have pos : 0 < q := by omega
    have j : phase % (q+r)+2 = q+r := by omega
    exact ⟨_,by omega,(exceptional_phase_test pos hr j).1 (good.resolve_left (by omega))⟩

theorem top_two_first (q : Nat) :
    (sample q 1).testBit q = true ∧ (sample q 1).testBit (q+1) = true := by
  have h3 : Top 3 1 := top_log2 (by decide : 3 ≠ 0)
  cases q with
  | zero => decide
  | succ k =>
    have h := top_step (top_orb h3 (fun _ => false) k) false
    rw [first_return,orb_succ]
    simpa only [Nat.add_comm 1 k] using And.intro h.2 h.1.1

theorem first_pair_exact (B : Nat) :
    let t := B+1
    let d := nu (sample t 1)-1
    exits (t+d) 1 = true ∧ ∀ i, i < d → exits (t+i) 1 = false := by
  let t := B+1
  let x := sample t 1
  have h := (sample_top t 0).1
  have hx : x ≠ 0 := by intro e; change x.testBit _ = true at h; simp [e] at h
  have f := nu_front hx
  have state (i : Nat) : sample (t+i) 1 = orb (fun _ => false) x i := by
    rw [first_return,advance (fun _ => false) (fun _ => false) 3 t i (fun _ _ => rfl)]
    rw [show x = orb (fun _ => false) 3 t from first_return t]
  let d := nu x-1
  have atD := (front_at f d (by dsimp [d]; omega)).1
  have r : nu x-d = 0 ∨ nu x-d = 1 := by dsimp [d]; omega
  change exits (t+d) 1 = true ∧ ∀ i, i < d → exits (t+i) 1 = false
  constructor
  · rw [exits,state]
    rcases r with e | e <;> rw [e] at atD <;> simp [ground] at atD <;> simp [atD]
  · intro i hi
    have less : i+1 < nu x := by dsimp [d] at hi; omega
    have atI := front_at f i (by omega)
    rw [exits,state,atI.2 0 (by omega),atI.2 1 (by omega)]; rfl

theorem first_black_window (B : Nat) : ∃ q, B < q ∧ q ≤ 2*B+2 ∧ (sample q 1).testBit 0 = true := by
  let t := B+1
  let x := sample t 1
  have on : x.testBit t = true := (top_two_first t).1
  have hx : x ≠ 0 := fun e => by simp [e] at on
  have f := nu_front hx
  have le : nu x ≤ t := by
    apply Nat.le_of_not_gt
    intro gt
    have z := f.2 t gt
    simp [on,ground] at z
  have eq : sample (t+nu x) 1 = orb (fun _ => false) x (nu x) := by
    rw [first_return,advance (fun _ => false) (fun _ => false) 3 t (nu x) (fun _ _ => rfl)]
    rw [show x = orb (fun _ => false) 3 t from first_return t]
  exact ⟨t+nu x,by dsimp [t]; omega,by dsimp [t] at *; omega,eq ▸ (wall_first f).1⟩

theorem distance_bound (q : Nat) : stripeDistance (sample q 1) ≤ q+1 := by
  have pair := top_two_first q
  have f := stripe_front (sample q 1)
  apply Nat.le_of_not_gt
  intro gt
  have a := f.2 q (by omega)
  have b := f.2 (q+1) (by omega)
  rw [pair.1] at a
  rw [pair.2] at b
  unfold ground at a b; rw [stripe_succ] at b
  cases e : stripe q <;> simp [e] at a b

theorem long_block_all_rotations (q r phase : Nat) (large : q+3 ≤ r) :
    ∃ t, t < q+2+r ∧ FirstFailure (block q r phase) t :=
  block_rotations (by omega) (Or.inr (by have := distance_bound q; omega)) phase

def exceptionalWord (r : Nat) :=
  Rule30PeriodTwoLadder.enc (fun i => if i+1=r then !stripe i else stripe i) r

theorem exceptional_residue {x r : Nat} (hr : 0 < r) :
    stripeDistance x = r-1 ↔ x % 2^r = exceptionalWord r := by
  have f := stripe_front x
  constructor
  · intro e
    rw [e] at f
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow,exceptionalWord,Rule30PeriodTwoLadder.testBit_enc]
    by_cases h : i < r
    · simp only [decide_eq_true h,Bool.true_and]
      by_cases last : i+1 = r
      · rw [ite_eq_left last]
        have bad := f.1
        rw [show r-1 = i by omega] at bad
        change x.testBit i ≠ (true && stripe i) at bad
        cases a : x.testBit i <;> cases b : stripe i <;> simp_all
      · rw [ite_eq_right last]
        simpa only [ground,Bool.true_and] using f.2 i (by omega)
    · simp [h]
  · intro eq
    apply front_unique f
    have bit (i : Nat) (hi : i < r) := congrArg (fun z : Nat => z.testBit i) eq
    have bits (i : Nat) (hi : i < r) : x.testBit i = if i+1=r then !stripe i else stripe i := by
      simpa only [Nat.testBit_mod_two_pow,exceptionalWord,Rule30PeriodTwoLadder.testBit_enc,
        decide_eq_true hi,Bool.true_and] using bit i hi
    constructor
    · rw [bits _ (by omega),ite_eq_left (by omega),ground,Bool.true_and]
      cases stripe (r-1) <;> decide
    · intro i hi; rw [bits i (by omega),ite_eq_right (by omega),ground,Bool.true_and]

theorem all_rotations_first_block_iff (q r : Nat) (hr : 3 ≤ r) :
    (∀ phase, ∃ t, t < q+2+r ∧ FirstFailure (block q r phase) t) ↔
      q = 0 ∨ sample q 1 % 2^r ≠ exceptionalWord r := by
  constructor
  · intro all
    by_cases z : q=0
    · exact Or.inl z
    · right; intro eq
      have j : (q+r-2)%(q+r)+2 = q+r := by rw [Nat.mod_eq_of_lt (by omega)]; omega
      obtain ⟨t,ht,bad⟩ := all (q+r-2)
      exact (exceptional_phase_test (by omega) hr j).2 ((exceptional_residue (by omega)).2 eq) t ht bad.1
  · intro h; apply block_rotations hr
    exact h.imp_right (fun ne e => ne ((exceptional_residue (by omega)).1 e))

theorem adjacent_lengths (q r : Nat) (hr : 3 ≤ r) :
    (∀ phase, ∃ t, t < q+2+r ∧ FirstFailure (block q r phase) t) ∨
    (∀ phase, ∃ t, t < q+2+(r+1) ∧ FirstFailure (block q (r+1) phase) t) := by
  by_cases h : stripeDistance (sample q 1) = r-1
  · exact Or.inr (block_rotations (by omega) (Or.inr (by omega)))
  · exact Or.inl (block_rotations hr (Or.inr h))

def blockRow (q r n : Nat) := orb (block q r (q+r-2)) 0 (q+2+n*(q+r))

theorem block_clock {q r : Nat} (hq : 0 < q) (hr : 3 ≤ r) (n : Nat) :
    let c := block q r (q+r-2)
    let a := q+2+n*(q+r)
    Pulse c a r ∧ ∀ i, i < q → c (a+r+i) = false := by
  let p := q+r
  let a := q+2+n*p
  have j : (p-2)%p = p-2 := Nat.mod_eq_of_lt (by dsimp [p]; omega)
  have clock (i : Nat) : block q r (p-2) (a+i) = decide (q ≤ (q+i)%p) := by
    change decide (q ≤ ((p-2)%p+(q+2+n*p+i))%p) = _
    rw [j,show p-2+(q+2+n*p+i)=(q+i)+(n+1)*p by rw [Nat.succ_mul]; dsimp [p]; omega]
    simp [Nat.add_mul_mod_self_right]
  change Pulse (block q r (p-2)) a r ∧ _
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i hi; rw [clock,Nat.mod_eq_of_lt (by dsimp [p]; omega)]; exact decide_eq_true (by omega)
  · rw [clock]; simp [p,Nat.ne_of_gt hq]
  · intro i hi
    change block q r (p-2) (a+r+i) = false
    rw [Nat.add_assoc,clock,← Nat.add_assoc,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_false (by omega)

theorem block_rows {q r : Nat} (hq : 0 < q) (hr : 3 ≤ r) :
    blockRow q r 0 = sample q 1 ∧ ∀ n, blockRow q r (n+1) =
      orb (fun _ => false) (orb (fun _ => true) (blockRow q r n) r) q := by
  let c := block q r (q+r-2)
  have off : (q+r-2)%(q+r)+2 = q+r := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  constructor
  · simpa [blockRow] using (two_suffix hq hr off).2.1
  · intro n
    let a := q+2+n*(q+r)
    have clk := block_clock hq hr n
    change orb c 0 (q+2+(n+1)*(q+r)) = _
    rw [show q+2+(n+1)*(q+r)=a+r+q by rw [Nat.succ_mul]; dsimp [a]; omega,
      advance c (fun _ => false) 0 (a+r) q clk.2,
      advance c (fun _ => true) 0 a r clk.1.1]
    rfl

theorem later_blocks_iff {q r : Nat} (hq : 0 < q) (hr : 3 ≤ r) :
    (∃ t, FirstFailure (block q r (q+r-2)) t) ↔
      ∃ n, blockRow q r n % 2^r ≠ exceptionalWord r := by
  let c := block q r (q+r-2)
  let p := q+r
  let a := fun n => q+2+n*p
  have j : (q+r-2)%(q+r)+2 = q+r := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  have pre := (two_suffix hq hr j).1
  have pos : 0 < p := by dsimp [p]; omega
  have clk (n : Nat) : Pulse c (a n) r ∧ ∀ i, i < q → c (a n+r+i) = false :=
    block_clock hq hr n
  have test (n : Nat) (h : ∀ t, t < a n → ¬Failed c t) :=
    pulse_test (by omega : 0 < r) (clk n).1 h (stripe_front (blockRow q r n))
  constructor
  · rintro ⟨t,bad,earlier⟩
    have base : q+2 ≤ t := Nat.le_of_not_gt (fun h => pre t h bad)
    let n := (t-(q+2))/p
    let i := (t-(q+2))%p
    have rem : i < p := Nat.mod_lt _ pos
    have eq : a n+i=t := by
      have decomp := Nat.div_add_mod (t-(q+2)) p
      dsimp [a,n,i]; rw [Nat.mul_comm] at decomp; omega
    have early (u : Nat) (hu : u < a n) := earlier u (by omega)
    refine ⟨n,fun e => ?_⟩
    by_cases during : i < r
    · exact (test n early).2 ((exceptional_residue (by omega)).2 e) t (by omega) bad
    · have off := (clk n).2 (i-r) (by dsimp [p] at rem; omega)
      rw [show a n+r+(i-r) = t by omega] at off
      exact Bool.noConfusion (off.symm.trans bad.1)
  · rintro ⟨n,ne⟩
    by_cases earlier : ∃ t, t < a n ∧ Failed c t
    · obtain ⟨t,_,f⟩ := earlier
      exact Rule30DrivenLeft.exists_least_nat ⟨t,f⟩
    · exact ⟨_,(test n (fun t ht f => earlier ⟨t,ht,f⟩)).1
        (fun e => ne ((exceptional_residue (by omega)).1 e))⟩

theorem all_rotations_eventually_iff {q r : Nat} (hq : 0 < q) (hr : 3 ≤ r) :
    (∀ phase, ∃ t, FirstFailure (block q r phase) t) ↔
      ∃ n, blockRow q r n % 2^r ≠ exceptionalWord r := by
  constructor
  · exact fun all => (later_blocks_iff hq hr).1 (all (q+r-2))
  · intro escape phase
    by_cases e : phase%(q+r)+2 = q+r
    · have j : (q+r-2)%(q+r) = q+r-2 := Nat.mod_eq_of_lt (by omega)
      have equal : block q r phase = block q r (q+r-2) := by
        funext t
        simp only [block,j,show phase%(q+r)=q+r-2 by omega]
      rw [equal]
      exact (later_blocks_iff hq hr).2 escape
    · exact ⟨_,simple_phases q r phase hr (Or.inr e)⟩

theorem black_trace_nonperiodic :
    ¬ EventuallyPeriodic (fun t => (orb (fun _ => true) 0 t).testBit 0) := by
  intro per
  apply Rule30DrivenLeft.no_periodic_column_of_all_white (c := fun _ => true) (s := fun _ => false)
    (fun _ _ => rfl) ⟨0,rfl⟩ ⟨0,1,by decide,fun _ _ => rfl⟩ (by decide : (-1 : Int) < 0)
  obtain ⟨T,P,pos,h⟩ := per
  exact ⟨T,P,pos,fun t ht => by
    change Rule30DrivenLeft.L (fun _ => true) (fun _ => false) (t+P) (-1) =
      Rule30DrivenLeft.L (fun _ => true) (fun _ => false) t (-1)
    rw [Rule30MarkedGapsBarriers.packed_white _ _ _ (by decide),
      Rule30MarkedGapsBarriers.packed_white _ _ _ (by decide)]
    exact h t ht⟩

theorem strict_internal_iff {c a r} (p : Pulse c a r) :
    (∃ i, i+1 < r ∧ Failed c (a+i)) ↔ stripeDistance (orb c 0 a)+1 < r := by
  let k := stripeDistance (orb c 0 a)
  have h := wall_first (stripe_front (orb c 0 a))
  have mid (i : Nat) (hi : i+1 < r) :
      Failed c (a+i) ↔ (orb (fun _ => true) (orb c 0 a) i).testBit 0 = true := by
    rw [fail_bits,p.1 i (by omega),Nat.add_assoc,p.1 _ hi,
      advance c (fun _ => true) 0 a i (fun j hj => p.1 j (by omega))]
    simp
  constructor
  · rintro ⟨i,hi,bad⟩
    by_cases le : k ≤ i
    · change k+1 < r; omega
    · exact False.elim (Bool.noConfusion ((h.2 i (by change i < k; omega)).symm.trans ((mid i hi).1 bad)))
  · intro short
    exact ⟨k,short,(mid k short).2 h.1⟩

def entry (q r phase : Nat) :=
  let j := phase%(q+r)
  if j ≤ q then q-j else (q+r-j)+q

theorem full_entry {q r : Nat} (hq : 0 < q) (hr : 3 ≤ r) (phase : Nat) :
    Pulse (block q r phase) (entry q r phase) r ∧
    orb (block q r phase) 0 (entry q r phase) =
      (if phase%(q+r) ≤ q then 0 else
       orb (fun _ => false) (orb (fun _ => true) 0 (q+r-phase%(q+r))) q) := by
  let p := q+r
  let j := phase%p
  let a := entry q r phase
  let c := block q r phase
  have hj : j < p := Nat.mod_lt _ (by dsimp [p]; omega)
  have clock (i : Nat) : c (a+i) = decide (q ≤ (q+i)%p) := by
    change decide (q ≤ (j+(a+i))%p) = _
    by_cases le : j ≤ q
    · have e : a = q-j := ite_eq_left le
      rw [e,show j+(q-j+i) = q+i by omega]
    · have e : a = p-j+q := ite_eq_right le
      rw [e,show j+(p-j+q+i) = p+(q+i) by omega,Nat.add_mod_left]
  refine ⟨⟨fun i hi => ?_,?_⟩,?_⟩
  · change c (a+i) = true
    rw [clock,Nat.mod_eq_of_lt (by dsimp [p]; omega)]; exact decide_eq_true (by omega)
  · change c (a+r) = false
    rw [clock]; simp [p,Nat.ne_of_gt hq]
  · by_cases le : j ≤ q
    · rw [ite_eq_left le]
      apply white_start
      intro i hi
      change i < a at hi
      rw [show a=q-j from ite_eq_left le] at hi
      change decide (q ≤ (j+i)%p) = false
      rw [Nat.mod_eq_of_lt (by dsimp [p] at *; omega)]; exact decide_eq_false (by omega)
    · rw [ite_eq_right le]
      change orb c 0 a = _
      rw [show a=p-j+q from ite_eq_right le,
        advance c (fun _ => false) 0 (p-j) q (fun i hi => by
          change decide (q ≤ (j+(p-j+i))%p) = false
          rw [show j+(p-j+i)=p+i by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by dsimp [p]; omega)]
          exact decide_eq_false (by omega))]
      have start := advance c (fun _ => true) 0 0 (p-j) (fun i hi => by
        change decide (q ≤ (j+(0+i))%p) = true
        rw [Nat.mod_eq_of_lt (by omega)]; exact decide_eq_true (by omega))
      simpa only [Nat.zero_add,orb] using congrArg (fun x => orb (fun _ => false) x q) start

theorem last_black_first_zero (q r : Nat) (hq : 0 < q) (hr : 3 ≤ r) :
    FirstFailure (block q r (q+r-1)) 0 := by
  have j : (q+r-1)%(q+r)=q+r-1 := Nat.mod_eq_of_lt (by omega)
  have h := simple_phases q r (q+r-1) hr (Or.inr (by rw [j]; omega))
  simpa [j,Nat.ne_of_gt hq,show ¬ q+r-1 ≤ q by omega,show q+r-1+1=q+r by omega] using h

theorem cofinal_all_lengths (B : Nat) : ∃ q, B < q ∧ q ≤ 2*B+2 ∧
    ∀ r, 3 ≤ r → ∀ phase, ∃ t, t < q+2+r ∧ FirstFailure (block q r phase) t := by
  obtain ⟨q,lo,hi,on⟩ := first_black_window B
  have f : Front true (sample q 1) 0 :=
    ⟨by simp [ground,stripe,on] at *,fun i h => by omega⟩
  have d := front_unique (stripe_front _) f
  exact ⟨q,lo,hi,fun r hr => block_rotations hr (Or.inr (by omega))⟩


end Ruliology.CellularAutomata.Rule30MultipulseReturns
