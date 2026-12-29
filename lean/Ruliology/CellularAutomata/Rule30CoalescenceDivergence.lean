module

public import Ruliology.CellularAutomata.Rule30ReturnCoalescenceAndGrowth
public import Ruliology.CellularAutomata.Rule30GapAndEchoBridges

/-!
# Convergence below a black boundary and separation of white return tests

The top two sites of an even interval settle in at most nine steps.
Removing them gives a linear convergence time for the entire interval.
A finite alternating extension maintains the boundary long enough to
separate arbitrarily large low-bit moduli. One failure-free restart
also gives an obstruction to a prescribed periodic tail.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30CoalescenceDivergence

open Rule30Jen Rule30MarkedGaps Rule30PeriodicRestartFamilies Rule30SecondReturnFamilies
open Rule30PeriodTwoLadder (L orb rn testBit_L enc testBit_enc enc_lt)
open Rule30ReturnCoalescenceAndGrowth
open Rule30GapAndEchoBridges (Survives)
open Rule30MarkedGapsBarriers (center_eq_word no_failure_before_gap)

set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- Packed `2 * r`-bit alternating integer with bit `i` equal to `[i % 2 = 0]` for `i < 2 * r`. -/
def checkerboard (r : Nat) := enc (fun i => decide (i % 2 = 0)) (2*r)

theorem checkerboard_value (r : Nat) : 3 * checkerboard r + 1 = 2^(2*r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    unfold checkerboard at *
    rw [show 2*(r+1) = 2*r+1+1 by omega, enc, enc, Nat.pow_succ, Nat.pow_succ]
    simp only [decide_eq_false (show ¬ (2*r+1)%2=0 by omega),
      decide_eq_true (show (2*r)%2=0 by omega), Bool.false_eq_true, ite_false,
      ite_true, Nat.zero_add]
    omega

/-- Hexadecimal digit `index` of `table`, counted from the least significant one. -/
def digit (table index : Nat) := (table >>> (4*index)) % 16

private def two (a b : Bool) := digit 0x3102 (a.toNat + 2*b.toNat)

private def four (a b c d : Bool) :=
  digit 0x3775591100008462 (a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat)

/-- The potential of the five cells east of a black wall, with `e` nearest the wall. It is at most 9, and 0 exactly when `e` is white
and `d` is black. -/
def five (a b c d e : Bool) :=
  digit 0x33377795555911110000000088446622
    (a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat + 16*e.toNat)

private def potential : Nat → Nat → Nat
  | 0, _ => 0
  | 1, x => two (x.testBit 0) (x.testBit 1)
  | 2, x => four (x.testBit 0) (x.testBit 1) (x.testBit 2) (x.testBit 3)
  | r+3, x => five (x.testBit (2*r+1)) (x.testBit (2*r+2)) (x.testBit (2*r+3))
      (x.testBit (2*r+4)) (x.testBit (2*r+5))

/-- The potential `q` is at most `bound`, is 0 only when `a` is black and `b` white, and its next value `q'` is smaller by at least one
until it is 0. -/
abbrev Falls (q bound : Nat) (a b : Bool) (q' : Nat) :=
  q ≤ bound ∧ (q = 0 → a = true ∧ b = false) ∧ q' ≤ q - 1

private theorem two_step : ∀ a b : Bool,
    Falls (two a b) 3 a b (two (rule b a false) (rule true b a)) := by decide +kernel

private theorem four_step : ∀ a b c d : Bool,
    Falls (four a b c d) 9 c d
      (four (rule b a false) (rule c b a) (rule d c b) (rule true d c)) := by decide +kernel

/-- Beside a black wall one tick lowers `five` by at least one until it is 0, whatever the next cell `z` to the east is. -/
theorem five_step : ∀ z a b c d e : Bool,
    Falls (five a b c d e) 9 d e
      (five (rule b a z) (rule c b a) (rule d c b) (rule e d c) (rule true e d)) := by
  decide +kernel

private def cost (r : Nat) := if r = 0 then 3 else 9

private theorem descent (r x y : Nat) (on : x.testBit (2*r+2) = true)
    (step : ∀ i < 2*r+2, y.testBit i = (L false x).testBit i) :
    Falls (potential (r+1) x) (cost r) (x.testBit (2*r)) (x.testBit (2*r+1))
      (potential (r+1) y) := by
  match r with
  | 0 =>
    rw [potential, potential, step 0 (by decide), step 1 (by decide), testBit_L, testBit_L, on]
    exact two_step _ _
  | 1 =>
    rw [potential, potential, step 0 (by decide), step 1 (by decide), step 2 (by decide),
      step 3 (by decide), testBit_L, testBit_L, testBit_L, testBit_L, on]
    exact four_step _ _ _ _
  | m+2 =>
    rw [show 2*(m+2) = 2*m+4 by omega] at on step ⊢
    rw [potential, potential, step _ (by omega), step _ (by omega), step _ (by omega),
      step _ (by omega), step _ (by omega), testBit_L, testBit_L, testBit_L, testBit_L,
      testBit_L, on, cost, ite_eq_right (by omega)]
    exact five_step (x.testBit (2*m)) _ _ _ _ _

/-- Linear convergence bound `9 * r - 6` for `2 * r` cells below a clamped black roof under white steps. -/
def relax (r : Nat) := 9*r - 6

theorem black_boundary_convergence (r : Nat) (x : Nat → Nat) (T J : Nat)
    (steps : ∀ t, T ≤ t → t < J → ∀ i < 2*r,
      (x (t+1)).testBit i = (L false (x t)).testBit i)
    (roof : ∀ t, T ≤ t → t ≤ J → (x t).testBit (2*r) = true)
    (time : T + relax r ≤ J) :
    ∀ i < 2*r, (x J).testBit i = decide (i%2=0) := by
  induction r generalizing T with
  | zero => intro i hi; omega
  | succ r ih =>
    rw [show 2*(r+1)=2*r+2 by omega] at steps roof ⊢
    have budget : T + cost r + relax r ≤ J := by
      unfold relax at *
      unfold cost
      split <;> omega
    have law (t : Nat) (lo : T ≤ t) (hi : t ≤ J) :=
      descent r (x t) (L false (x t)) (roof t lo hi) (fun _ _ => rfl)
    have bound (t : Nat) (lo : T ≤ t) (hi : t ≤ J) :
        potential (r+1) (x t) ≤ T + cost r - t := by
      induction t with
      | zero => have := (law 0 lo hi).1; omega
      | succ t prev =>
        by_cases h : T ≤ t
        · have := prev h (by omega)
          have dec := (descent r (x t) (x (t+1)) (roof t h (by omega))
            (steps t h hi)).2.2
          omega
        · have := (law (t+1) lo hi).1
          omega
    have done (t : Nat) (lo : T + cost r ≤ t) (hi : t ≤ J) :=
      (law t (by omega) hi).2.1 (by have := bound t (by omega) hi; omega)
    intro i hi
    by_cases small : i < 2*r
    · exact ih (T + cost r) (fun t ht hj k hk => steps t (by omega) hj k (by omega))
        (fun t ht hj => (done t ht hj).1) budget i small
    obtain ⟨a,b⟩ := done J (by omega) (by omega)
    rcases (show i=2*r ∨ i=2*r+1 by omega) with h | h
    · rw [h,a,decide_eq_true (by omega)]
    · rw [h,b,decide_eq_false (by omega)]

/-- One white-driver left-half step on `k` low bits below a clamped black bit at position `k`. -/
def boxStep (k u : Nat) := L false (2^k + u) % 2^k

/-- Iterated `t`-step trajectory of `boxStep k` starting from `u`. -/
def box (k u : Nat) : Nat → Nat
  | 0 => u
  | t+1 => boxStep k (box k u t)

private theorem box_lt {k u : Nat} (hu : u < 2^k) (t : Nat) : box k u t < 2^k := by
  cases t with
  | zero => exact hu
  | succ t => exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem box_convergence {r u t : Nat} (hu : u < 2^(2*r)) (ht : relax r ≤ t) :
    box (2*r) u t = checkerboard r := by
  let x := fun s => 2^(2*r) + box (2*r) u s
  have bits (s i : Nat) (hi : i < 2*r) : (x s).testBit i = (box (2*r) u s).testBit i :=
    Nat.testBit_two_pow_add_gt hi _
  have stable := black_boundary_convergence r x 0 t (by
      intro s _ _ i hi
      rw [bits _ _ hi,box,boxStep,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]) (by
      intro s _ _
      unfold x
      rw [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow (box_lt hu s)]
      rfl) (by omega)
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 2*r
  · rw [← bits _ _ hi,stable _ hi,checkerboard,testBit_enc,decide_eq_true hi,Bool.true_and]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (box_lt hu t)
        (Nat.pow_le_pow_right (by decide) (by omega))),checkerboard,testBit_enc,
        decide_eq_false hi,Bool.false_and]

theorem relax_le_pow (r : Nat) : relax r ≤ 2^(2*r) := by
  unfold relax
  induction r with
  | zero => decide
  | succ r ih =>
    by_cases z : r = 0
    · subst r; decide
    rw [show 2*(r+1)=2*r+2 by omega, Nat.pow_add]
    have := Nat.pow_le_pow_right (n:=2) (by decide) (show 2 ≤ 2*r by omega)
    omega

theorem box_at_pow {r u : Nat} (hu : u < 2^(2*r)) :
    box (2*r) u (2^(2*r)) = checkerboard r :=
  box_convergence hu (relax_le_pow r)

theorem unique_fixed_point {r u : Nat} (hu : u < 2^(2*r)) :
    boxStep (2*r) u = u ↔ u = checkerboard r := by
  constructor
  · intro heq
    have fixed (t : Nat) : box (2*r) u t = u := by
      induction t with
      | zero => rfl
      | succ t ih => rw [box,ih,heq]
    exact (fixed _).symm.trans (box_at_pow hu)
  · rintro rfl
    have h := box_convergence (t:=relax r + 1) hu (by omega)
    rwa [box,box_convergence hu (Nat.le_refl _)] at h

theorem frozen_checkerboard (c : Nat → Bool) (k n t i : Nat) (hi : i+t < 2*n) :
    (orb c (checkerboard n <<< k) t).testBit (k+i) = decide (i%2=0) := by
  induction t generalizing i with
  | zero =>
    rw [orb,Nat.testBit_shiftLeft]
    simp [checkerboard,testBit_enc,show i < 2*n by omega]
  | succ t ih =>
    rw [orb,testBit_L,Nat.add_assoc,ih (i+1) (by omega),ih i (by omega)]
    cases i with
    | zero => simp
    | succ i =>
      rw [show k+i.succ=k+i+1 by omega,rn,ih i (by omega)]
      by_cases e : i%2=0
      · simp [e,show ¬ (i+1)%2=0 by omega,show (i+1+1)%2=0 by omega]
      · simp [e,show (i+1)%2=0 by omega,show ¬ (i+1+1)%2=0 by omega]

theorem agreement_above_checkerboard (c d : Nat → Bool) (k n t : Nat)
    (ht : t < 2*n) : ∀ i, k ≤ i →
    (orb c (checkerboard n <<< k) t).testBit i =
      (orb d (checkerboard n <<< k) t).testBit i := by
  induction t with
  | zero => intros; rfl
  | succ t ih =>
    intro i hi
    by_cases e : i=k
    · subst i
      exact (frozen_checkerboard c k n (t+1) 0 (by omega)).trans
        (frozen_checkerboard d k n (t+1) 0 (by omega)).symm
    obtain ⟨m,rfl⟩ : ∃ m, i=m+1 := ⟨i-1,by omega⟩
    rw [orb,orb,testBit_L,testBit_L,rn,rn,ih (by omega) m (by omega),
      ih (by omega) (m+1) (by omega),ih (by omega) (m+1+1) (by omega)]

theorem checkerboard_agreement (c d : Nat → Bool) (r n T J : Nat)
    (hc : ∀ t, T ≤ t → t < J → c t = false)
    (hd : ∀ t, T ≤ t → t < J → d t = false)
    (room : J < 2*n) (time : T + relax r ≤ J) :
    orb c (checkerboard n <<< (2*r)) J = orb d (checkerboard n <<< (2*r)) J := by
  have low (b : Nat → Bool) (h : ∀ t, T ≤ t → t < J → b t = false) :=
    black_boundary_convergence r (orb b (checkerboard n <<< (2*r))) T J
      (fun t ht hj i _ => by rw [orb,h t ht hj])
      (fun t _ hj => frozen_checkerboard b (2*r) n t 0 (by omega)) time
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 2*r
  · exact (low c hc i hi).trans (low d hd i hi).symm
  · exact agreement_above_checkerboard c d _ _ _ room i (by omega)

theorem checkerboard_hit {r j n : Nat} (time : relax r ≤ j) (room : j+2 < 2*n) :
    meet j (checkerboard n <<< (2*r)) = true := by
  let c := fun t : Nat => decide (t < 2)
  let x := checkerboard n <<< (2*r)
  have h := checkerboard_agreement c (fun _ => false) r n 2 (2+j)
    (fun t ht _ => decide_eq_false (by omega)) (fun _ _ _ => rfl) (by omega) (by omega)
  rw [advance c (fun _ => false) x 2 j (fun i _ => decide_eq_false (by omega)),
    Nat.add_comm 2 j] at h
  exact beq_iff_eq.mpr h

theorem checkerboard_hit_at_pow (r : Nat) :
    meet (2^(2*r)) (checkerboard (2^(2*r)+4) <<< (2*r)) = true :=
  checkerboard_hit (relax_le_pow r) (by omega)

theorem minimumBits_ge_linear {r j : Nat} (hr : 1 ≤ r) (hj : relax r ≤ j) :
    2*r+1 ≤ minimumBits j := by
  let n := j+4
  let x := checkerboard n <<< (2*r)
  have h : 2^(2*r) ∣ x := by
    unfold x
    rw [Nat.shiftLeft_eq]
    exact Nat.dvd_mul_left _ _
  have h4 : 4 ∣ x :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 2 ≤ 2*r by omega)) h
  exact persistent_lower_bound (j:=j) (Nat.mod_eq_zero_of_dvd h4)
    (Nat.mod_eq_zero_of_dvd h) (checkerboard_hit hj (by unfold n; omega)) 0

theorem minimumBits_ge_of_pow {r j : Nat} (hr : 2 ≤ r) (hj : 2^(2*r) ≤ j) :
    2*r+1 ≤ minimumBits j :=
  minimumBits_ge_linear (by omega) (Nat.le_trans (relax_le_pow r) hj)

theorem minimumBits_growth {j : Nat} (hj : 3 ≤ j) :
    2*j+5 ≤ 9*minimumBits j ∧ minimumBits j ≤ 2*j+3 := by
  have h := minimumBits_ge_linear (r:=(j+6)/9) (j:=j) (by omega) (by unfold relax; omega)
  exact ⟨by omega,(least_modulus j).1⟩

theorem minimumBits_tendsto_infty : ∀ B : Nat, ∃ J : Nat, ∀ j : Nat, J ≤ j → B ≤ minimumBits j := by
  intro B
  refine ⟨relax (B/2+1),fun j hj => ?_⟩
  have := minimumBits_ge_linear (by omega) hj
  omega

theorem minimumBits_unbounded (B : Nat) : ∃ j, B < minimumBits j := by
  obtain ⟨J,h⟩ := minimumBits_tendsto_infty (B+1)
  exact ⟨J,h J (Nat.le_refl _)⟩

/-- Periodic `P`-bit driver reading bit `u % P` of `w` at tick `u`. -/
def bits (P w u : Nat) : Bool := w.testBit (u % P)

/-- Every nonzero `P`-bit periodic driver `bits P w` (`0 < w < 2^P`) hits `FirstFailure` before tick `B`. -/
def FailsBefore (P B : Nat) :=
  ∀ w : Nat, w ≠ 0 → w < 2^P → ∃ l < B, FirstFailure (bits P w) l

theorem no_period_at_onset_of_single_survival {T P B s : Nat} (pos : 0 < P)
    (fails : FailsBefore P B) (late : T ≤ s) (ok : Survives s B)
    (black : ∃ t ≥ s, Rule30Prize.center t = true) :
    ¬ ∀ t, T ≤ t → Rule30Prize.center (t+P) = Rule30Prize.center t := by
  intro per
  have eq := center_eq_word pos late per
  let w := Rule30MarkedGapsBarriers.enc (fun i => cell (s+i) 0) P
  have ne : w ≠ 0 := by
    intro z
    obtain ⟨t,ht,h⟩ := black
    have e : cell (s+(t-s)) 0 = w.testBit ((t-s)%P) := congrFun eq (t-s)
    rw [Nat.add_sub_of_le ht,z,Nat.zero_testBit] at e
    exact Bool.false_ne_true (e.symm.trans h)
  obtain ⟨l,lt,bad,_⟩ := fails w ne (Rule30MarkedGapsBarriers.enc_lt _ P)
  apply ok l lt
  rw [eq]
  exact bad

theorem black_after (s : Nat) : ∃ t ≥ s, Rule30Prize.center t = true := by
  apply Classical.byContradiction
  intro absent
  have z (t : Nat) (h : s ≤ t) : Rule30Prize.center t = false :=
    Bool.eq_false_iff.mpr (fun e => absent ⟨t,h,e⟩)
  exact Rule30Prize.center_not_eventually_period_one
    ⟨s,fun t ht => (z (t+1) (by omega)).trans (z t ht).symm⟩

theorem no_period_of_single_survival {T P B s : Nat} (pos : 0 < P)
    (fails : FailsBefore P B) (late : T ≤ s) (ok : Survives s B) :
    ¬ ∀ t, T ≤ t → Rule30Prize.center (t+P) = Rule30Prize.center t :=
  no_period_at_onset_of_single_survival pos fails late ok (black_after s)

theorem no_period_at_onset_of_single_gap {T P B s : Nat} (pos : 0 < P)
    (fails : FailsBefore P B) (late : T ≤ s)
    (gap : ∀ q : Int, -(B : Int) ≤ q → q < 0 → cell s q = false) :
    ¬ ∀ t, T ≤ t → Rule30Prize.center (t+P) = Rule30Prize.center t :=
  no_period_of_single_survival pos fails late (no_failure_before_gap gap)

end Ruliology.CellularAutomata.Rule30CoalescenceDivergence
