module

public import Ruliology.CellularAutomata.Rule30DoublePulseReturns
public import Ruliology.CellularAutomata.Rule30DrivenLogWindow
public import Ruliology.CellularAutomata.Rule30ZeroBoundary

/-!
# Windows of first returns for double pulses

For a white west restart driven by q whites and two blacks, the first
return sees the zero-driven row from the packed start 3 at time q.
Its low two bits are nonzero exactly when the head is black at q or q+1.
A black cell four places in from the moving edge gives two consecutive
first-return gaps in every interval [A,2A) with A at least two.

The same edge disagrees with the fixed stripe. Hence there is a white
head in every such interval from A = 3. In [A,4A) two adjacent gaps have
the same exact first failure tick when both drivers start black, with
opposite offsets on the second pulse. This includes first returns with a
white head, outside the black-head family.

For any fixed positive p the event of exact failure at tick 2q+2 from
the white phase cannot depend just on q modulo p on any sufficiently
late [A,2A). This uses the driven logarithmic window bound at the wall.
These results do not settle escape after a missed first return.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30DoublePulseWindows

open Rule30MarkedGaps Rule30PeriodicRestartFamilies Rule30DoublePulseReturns
open Rule30PeriodTwoLadder (orb orb_succ rn testBit_L startOf orb_zero_eq_L)
open Rule30DrivenLeft (L L_succ L_zero L_col0)
open Rule30DrivenWindow.Carpet (History West Window)
open Rule30DrivenLogWindow (LeftmostAt leftmost_masked_window_at)

def row (t : Nat) : Nat := orb (fun _ => false) 3 t
def head (t : Nat) : Bool := (row t).testBit 0

private theorem next_bit (t i : Nat) :
    (row (t+1)).testBit i = ((row t).testBit (i+1) ^^
      ((row t).testBit i || rn false (row t) i)) := by
  unfold row
  rw [orb_succ, testBit_L]

theorem exit_iff (q : Nat) :
    exits q 1 = true ↔ head q = true ∨ head (q+1) = true := by
  unfold exits head
  rw [first_return]
  change ((row q).testBit 0 || (row q).testBit 1) = true ↔ _
  rw [next_bit]
  change ((row q).testBit 0 || (row q).testBit 1) = true ↔
    (row q).testBit 0 = true ∨
    ((row q).testBit 1 ^^ ((row q).testBit 0 || false)) = true
  cases (row q).testBit 0 <;> cases (row q).testBit 1 <;> decide

/-- All rotations of both gaps escape as soon as the shared head is black. -/
theorem adjacent_of_black {q : Nat} (on : head (q+1) = true) :
    exits q 1 = true ∧ exits (q+1) 1 = true := by
  exact ⟨(exit_iff q).2 (Or.inr on), (exit_iff (q+1)).2 (Or.inl on)⟩

/-- At time k+3 the first five cells from the expanding edge read 110*1. -/
theorem edge_band (k : Nat) :
    (row (k+3)).testBit k = true ∧
    (row (k+3)).testBit (k+2) = false ∧
    (row (k+3)).testBit (k+3) = true ∧
    (row (k+3)).testBit (k+4) = true ∧
    ∀ i ≥ k+5, (row (k+3)).testBit i = false := by
  induction k with
  | zero =>
    refine ⟨by decide, by decide, by decide, by decide, fun i hi => ?_⟩
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
      (by decide : row (0+3) < 2^5) (Nat.pow_le_pow_right (by decide) hi))
  | succ k ih =>
    obtain ⟨inner, hole, near, top, far⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show (row (k+3+1)).testBit (k+1) = true
      rw [next_bit, hole, rn, inner] <;> simp
    · show (row (k+3+1)).testBit (k+3) = false
      rw [next_bit, top, near] <;> simp
    · show (row (k+3+1)).testBit (k+4) = true
      rw [next_bit, far (k+4+1) (by omega), top] <;> simp
    · show (row (k+3+1)).testBit (k+4+1) = true
      rw [next_bit, far (k+4+1+1) (by omega), far (k+4+1) (by omega), rn, top] <;> rfl
    · intro i hi
      show (row (k+3+1)).testBit i = false
      cases i with
      | zero => omega
      | succ i =>
        rw [next_bit, far (i+1+1) (by omega), far (i+1) (by omega), rn,
            far i (by omega)] <;> rfl

theorem black_interior (A : Nat) (ha : 2 ≤ A) :
    ∃ t, A < t ∧ t < 2*A ∧ head t = true := by
  have on := (edge_band (A-2)).1
  rw [show A-2+3 = A+1 by omega] at on
  obtain ⟨t, lo, hi, hit⟩ := black_reaches_wall 3 (A-2) (A+1) on
  exact ⟨t, by omega, by omega, hit⟩

/-- Both parities occur among the first-return gaps in one doubling window. -/
theorem adjacent_first_returns (A : Nat) (ha : 2 ≤ A) :
    ∃ q, A ≤ q ∧ q+1 < 2*A ∧ exits q 1 = true ∧ exits (q+1) 1 = true := by
  obtain ⟨t, lo, hi, on⟩ := black_interior A ha
  refine ⟨t-1, by omega, by omega, adjacent_of_black (q := t-1) ?_⟩
  rwa [show t-1+1 = t by omega]

private def film : History := fun t i => L (fun _ => false) (startOf 3) t (i-1)

private theorem film_head (t : Nat) : film t 0 = head t := by
  show L (fun _ => false) (startOf 3) t (-1) = head t
  rw [orb_zero_eq_L 3 t (-1) (by decide)] <;> rfl

private theorem film_wall (t : Nat) : film t 1 = false :=
  L_col0 (c := fun _ => false) (s := startOf 3) t

private theorem film_west : West film := by
  intro t i hi
  unfold film
  rw [L_succ (by omega : i-1 < 0), show i+1-1 = i-1+1 by omega]

private theorem film_edge : LeftmostAt film 0 (-(1 : Int)) := by
  refine ⟨by decide, ?_⟩
  intro i hi
  unfold film
  rw [L_zero (by omega : i-1 < 0), startOf, ite_eq_left (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 3 < 2^2)
    (Nat.pow_le_pow_right (by decide) (by omega)))

private def initial (k : Nat) := startOf 3 (-(k : Int))

private theorem depth (t i : Nat) :
    Rule30ZeroBoundary.zrow initial t (i+1) = (row t).testBit i := by
  change Rule30ZeroBoundary.zrow (fun k : Nat => startOf 3 (-(k : Int))) t (i+1) = _
  rw [← Rule30ZeroBoundary.L_eq_zrow (startOf 3) t (i+1) (by omega),
      orb_zero_eq_L 3 t (-((i+1 : Nat) : Int)) (by omega)]
  rw [show (-1 - (-((i+1 : Nat) : Int))).toNat = i by omega] <;> rfl

theorem white_in_window (A : Nat) (ha : 3 ≤ A) :
    ∃ t, A ≤ t ∧ t < 2*A ∧ head t = false := by
  apply Classical.byContradiction
  intro none
  have eq (i : Nat) (hi : i < A) : (row A).testBit i = Rule30ZeroBoundary.stripe (i+1) := by
    rw [← depth, ← Rule30ZeroBoundary.zrow_stripe A (i+1)]
    apply Rule30ZeroBoundary.zrow_det
    intro j hj
    have on : head (A+j) = true := by
      cases h : head (A+j) with
      | false => exact False.elim (none ⟨A+j, by omega, by omega, h⟩)
      | true => rfl
    rw [Rule30ZeroBoundary.zrow_stripe]
    exact (depth (A+j) 0).trans on
  obtain ⟨inner, hole, _⟩ := edge_band (A-3)
  rw [show A-3+3 = A by omega] at inner hole
  rw [eq (A-3) (by omega)] at inner
  rw [eq (A-3+2) (by omega), show A-3+2+1 = A-3+1+2 by omega,
      Rule30ZeroBoundary.stripe_add_two, inner] at hole
  contradiction

/-- Two adjacent gaps, with first-return offsets 1 and 0 respectively. -/
theorem rise_in_two_windows (A : Nat) (ha : 3 ≤ A) :
    ∃ q, A ≤ q ∧ q+1 < 4*A ∧ head q = false ∧ head (q+1) = true := by
  obtain ⟨u, ulo, uhi, off⟩ := white_in_window A ha
  obtain ⟨v, vlo, vhi, on⟩ := black_interior (2*A) (by omega)
  obtain ⟨t, ⟨lo, ht⟩, least⟩ := Rule30DrivenLeft.exists_least_nat
    (P := fun t => u < t ∧ head t = true) ⟨v, by omega, on⟩
  have tv : t ≤ v := Nat.le_of_not_gt (fun h => least v h ⟨by omega, on⟩)
  refine ⟨t-1, by omega, by omega, ?_, by rwa [show t-1+1 = t by omega]⟩
  by_cases e : t-1 = u
  · rwa [e]
  cases h : head (t-1) with
  | false => rfl
  | true => exact False.elim (least (t-1) (by omega) ⟨by omega, h⟩)

theorem paired_exact (A : Nat) (ha : 3 ≤ A) :
    ∃ q, A ≤ q ∧ q+1 < 4*A ∧
      FirstFailure (burst q) (q+3) ∧ FirstFailure (burst (q+1)) (q+3) ∧
      FirstFailure (double q 0) (2*q+3) ∧ FirstFailure (double (q+1) 0) (2*q+4) := by
  obtain ⟨q, lo, hi, off, on⟩ := rise_in_two_windows A ha
  obtain ⟨e, e'⟩ := adjacent_of_black (q := q) on
  have first (j : Nat) (hj : 0 < j) (hit : exits j 1 = true) :
      FirstFailure (burst j) (j+2 + if head j then 0 else 1) := by
    have ff := burst_first hj hit (fun k hk => by
      have zero : k = 0 := by omega
      subst k
      simp [exits, sample])
    rw [Nat.one_mul, first_return] at ff
    exact ff
  have f : FirstFailure (burst q) (q+3) := by
    simpa [off] using first q (by omega) e
  have f' : FirstFailure (burst (q+1)) (q+3) := by
    simpa [on] using first (q+1) (by omega) e'
  refine ⟨q, lo, hi, f, f', ?_, ?_⟩
  · have rot := ((double_rotations (q := q) (by omega) 0).2 (by simp) _).2 f
    simpa [show 2*q+3 = q+(q+3) by omega] using rot
  · have rot := ((double_rotations (q := q+1) (by omega) 0).2 (by simp) _).2 f'
    simpa [show 2*q+4 = q+1+(q+3) by omega] using rot

/-- Failure at the first tick of the second pulse, starting at the first white. -/
def Direct (q : Nat) : Prop := FirstFailure (double q 0) (q+(q+2))

theorem direct_iff {q : Nat} (hq : 0 < q) : Direct q ↔ head q = true := by
  have rot : Direct q ↔ FirstFailure (burst q) (q+2) := by
    simpa [Direct] using (double_rotations hq 0).2 (by simp) (q+2)
  rw [rot]
  constructor
  · intro ff
    have bad : Failed (burst q) (1*(q+2)+0) := by simpa using ff.1
    have h := (burst_failure_phase hq 1 0 (by omega)).1 bad
    rcases h with h | h
    · have b := h.2
      rw [first_return] at b
      exact b
    · exact False.elim ((by decide : (0 : Nat) ≠ 1) h.1)
  · intro on
    have b : (sample q 1).testBit 0 = true := by
      rw [first_return]
      exact on
    have hit : exits q 1 = true := by simp [exits, b]
    have ff := burst_first hq hit (fun k hk => by
      have zero : k = 0 := by omega
      subst k
      simp [exits, sample])
    simpa [b] using ff

/-- A periodic direct-failure indicator inherits the driven west window bound. -/
theorem direct_window {a b p M : Nat} (hp : 0 < p) (ha : 0 < a)
    (old : Rule30DrivenWindow.WindowLog.deadline p (M+1) ≤ a)
    (per : ∀ q, a ≤ q → q+p < b → (Direct (q+p) ↔ Direct q)) :
    b+M < 2*a := by
  have centre : Window film 0 a b p := by
    intro q lo hi
    rw [film_head, film_head]
    have eq := per q lo hi
    rw [direct_iff (by omega : 0 < q+p), direct_iff (by omega : 0 < q)] at eq
    cases e : head (q+p) <;> cases f : head q <;> simp [e, f] at eq ⊢
  exact leftmost_masked_window_at film_west (d := 1) (M := M) film_edge hp old centre
    (fun q lo hi => by rw [centre q lo hi, film_wall, film_wall])

/-- Even a different residue table for each binary length fails on every
sufficiently large complete length block. The test only asks about tick 2q+2. -/
theorem no_residue_table {a p : Nat} (hp : 0 < p) (ha : 0 < a)
    (old : Rule30DrivenWindow.WindowLog.deadline p 1 ≤ a) (f : Nat → Prop) :
    ¬ ∀ q, a ≤ q → q < 2*a → (Direct q ↔ f (q % p)) := by
  intro tab
  have h := direct_window (M := 0) (b := 2*a) hp ha old (fun q lo hi => by
    rw [tab (q+p) (by omega) hi, tab q lo (by omega), Nat.add_mod_right])
  omega

end Ruliology.CellularAutomata.Rule30DoublePulseWindows
