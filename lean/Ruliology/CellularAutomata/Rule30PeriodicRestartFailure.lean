module

public import Ruliology.CellularAutomata.Rule30DoublePulseReturns

/-!
# Periodic white restarts, forced run lengths and erasure of isolated black ticks

For the periodic-failure hypothesis in the marked-gap and late-survival reductions,
it suffices to check cyclic words with no isolated black ticks. A passing isolated
tick can be changed to white without changing the driven west row. A surviving
nonzero word must retain a pair, so the erased word is still nonzero.

At the beginning of any complete black run, the first disagreement of the west
row with the alternating low bits 0,1,0,1,... determines the only possible length
of a passing run. The first run from white must have length two. Until the next
pair, isolated blacks may be ignored, so the row there is the kit's first return
from a double pulse. This gives a uniform two-run exclusion even with intervening
isolated blacks. Independently, the leading two cells of the expanding west edge
are black, which excludes every phase of any period P containing a black stretch
of length r with 2*r > P+2. Both exclusions give a first failure before 2*P.

The unrestricted periodic-failure hypothesis remains open. It is equivalent to
failure on the residual words, which have no cyclic singletons, begin with 110,
pass the compatibility test and have no dominant black stretch.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PeriodicRestartFailure

open Rule30MarkedGaps Rule30PeriodicRestartFamilies
open Rule30DrivenLeft (exists_least_nat)
open Rule30PeriodTwoLadder (L orb orb_succ rn testBit_L)
open Rule30MarkedGapsBarriers (enc enc_lt testBit_enc)

private theorem first_black {P w : Nat} (hw : w ≠ 0) (lt : w < 2 ^ P) :
    ∃ a < P, (fun u => w.testBit (u % P)) a = true ∧
      ∀ i < a, (fun u => w.testBit (u % P)) i = false := by
  have someBit : ∃ i, w.testBit i = true := by
    apply Classical.byContradiction
    intro none
    apply hw
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit]
    cases b : w.testBit i with
    | false => rfl
    | true => exact False.elim (none ⟨i, b⟩)
  obtain ⟨a, ha, least⟩ := exists_least_nat someBit
  change w.testBit a = true at ha
  have small : a < P := by
    by_cases h : a < P
    · exact h
    · have off : w.testBit a = false := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) (show P ≤ a by omega)))
      rw [off] at ha
      contradiction
  refine ⟨a, small, ?_, ?_⟩
  · simpa only [Nat.mod_eq_of_lt small] using ha
  · intro i hi
    show w.testBit (i % P) = false
    rw [Nat.mod_eq_of_lt (show i < P by omega)]
    cases b : w.testBit i with
    | false => rfl
    | true => exact False.elim (least i hi b)

private theorem pass_head {c : Nat → Bool} {t : Nat} (on : c t = true)
    (ok : ¬ Failed c t) : (orb c 0 t).testBit 0 = !(c (t+1)) := by
  have ne : (orb c 0 t).testBit 0 ≠ c (t+1) :=
    fun e => ok ((fail_bits c t).2 ⟨on, e⟩)
  cases h : c (t+1) <;> cases b : (orb c 0 t).testBit 0 <;> simp_all

private theorem quiet_step {c : Nat → Bool} {t : Nat}
    (quiet : c t = true → c (t+1) = false) (ok : ¬ Failed c t) :
    L (c t) (orb c 0 t) = L false (orb c 0 t) := by
  cases on : c t with
  | false => rfl
  | true =>
    have head := pass_head on ok
    rw [quiet on] at head
    apply Nat.eq_of_testBit_eq
    intro i
    rw [testBit_L, testBit_L]
    cases i with
    | zero => simp [head, rn]
    | succ i => rfl

/-- Each black tick has at least one black neighbour in the cyclic word. -/
def Paired (P : Nat) (c : Nat → Bool) : Prop :=
  ∀ t, c t = true → c (t+1) = true ∨ c (t+(P-1)) = true

def erase (P : Nat) (c : Nat → Bool) (t : Nat) : Bool :=
  c t && (c (t+1) || c (t+(P-1)))

private theorem erase_pair {P : Nat} {c : Nat → Bool} (hp : 0 < P)
    (per : ∀ t, c (t+P) = c t) {t : Nat} (on : c t = true) (next : c (t+1) = true) :
    erase P c t = true ∧ erase P c (t+1) = true := by
  have back : c (t+1+(P-1)) = true := by
    rw [show t+1+(P-1) = t+P by omega, per, on]
  simp [erase, on, next, back]

theorem erase_paired {P : Nat} {c : Nat → Bool} (hp : 0 < P)
    (per : ∀ t, c (t+P) = c t) : Paired P (erase P c) := by
  intro t h
  simp only [erase, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨on, near⟩ := h
  rcases near with next | prev
  · exact Or.inl (erase_pair hp per on next).2
  · have fwd : c (t+(P-1)+1) = true := by
      rw [show t+(P-1)+1 = t+P by omega, per, on]
    exact Or.inr (erase_pair hp per prev fwd).1

/-- Erasing cyclic singletons preserves every passing prefix, including its last check. -/
theorem erase_preserves {P : Nat} {c : Nat → Bool} (hp : 0 < P)
    (per : ∀ t, c (t+P) = c t) {N : Nat} (ok : ∀ t < N, ¬ Failed c t) :
    ∀ t < N, ¬ Failed (erase P c) t := by
  have rows : ∀ t ≤ N, orb (erase P c) 0 t = orb c 0 t := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      rw [orb_succ, orb_succ, ih (by omega)]
      cases h : erase P c t with
      | false =>
        apply Eq.symm
        refine quiet_step ?_ (ok t (by omega))
        intro on
        cases e : c (t+1) with
        | false => rfl
        | true => exact Bool.noConfusion (h.symm.trans (erase_pair hp per on e).1)
      | true =>
        simp only [erase, Bool.and_eq_true] at h
        rw [h.1]
  intro t ht bad
  obtain ⟨h, b⟩ := (fail_bits _ _).1 bad
  simp only [erase, Bool.and_eq_true] at h
  have on : c t = true := h.1
  have eq : erase P c (t+1) = c (t+1) := by
    cases e : c (t+1) with
    | false => simp [erase, e]
    | true => exact (erase_pair hp per on e).2
  rw [rows t (by omega), eq] at b
  exact ok t ht ((fail_bits _ _).2 ⟨on, b⟩)

private theorem encode_period {P : Nat} {c : Nat → Bool} (hp : 0 < P)
    (per : ∀ t, c (t+P) = c t) :
    (fun u => (enc c P).testBit (u % P)) = c := by
  funext u
  show (enc c P).testBit (u % P) = c u
  rw [testBit_enc, decide_eq_true (Nat.mod_lt u hp), Bool.true_and]
  have h := Rule30Jen.periodic_mul (T := 0) (f := c) (P := P)
    (fun t _ => per t) (u / P) (u % P) (by omega)
  rw [show u % P + u / P * P = u by rw [Nat.mul_comm]; exact Nat.mod_add_div u P] at h
  exact h.symm

/-- It suffices to prove periodic failure after excluding all cyclic singleton runs. -/
theorem pf_of_paired
    (fails : ∀ P w, 0 < P → w ≠ 0 → w < 2 ^ P →
      Paired P (fun u => w.testBit (u % P)) → ∃ l, FirstFailure (fun u => w.testBit (u % P)) l) :
    ∀ P w, 0 < P → w ≠ 0 → w < 2 ^ P → ∃ l, FirstFailure (fun u => w.testBit (u % P)) l := by
  intro P w hp hw lt
  let c := fun u => w.testBit (u % P)
  have per (t : Nat) : c (t+P) = c t := by simp only [c, Nat.add_mod_right]
  obtain ⟨a, _, on, white⟩ := first_black hw lt
  change c a = true at on
  change ∀ i < a, c i = false at white
  cases next : c (a+1) with
  | false => exact ⟨a, zero_then_ten white on next⟩
  | true =>
    have pe (t : Nat) : erase P c (t+P) = erase P c t := by
      unfold erase
      rw [show t+P+1 = t+1+P by omega, show t+P+(P-1) = t+(P-1)+P by omega, per, per, per]
    have he := encode_period hp pe
    have nz : enc (erase P c) P ≠ 0 := by
      intro e
      have b := congrFun he a
      change (enc (erase P c) P).testBit (a % P) = erase P c a at b
      rw [e, Nat.zero_testBit, (erase_pair hp per on next).1] at b
      contradiction
    have get := fails P _ hp nz (enc_lt _ P)
    rw [he] at get
    obtain ⟨l, bad, _⟩ := get (erase_paired hp per)
    have hit : ∃ i, Failed c i := by
      apply Classical.byContradiction
      intro none
      exact erase_preserves hp per (N := l+1) (fun t _ h => none ⟨t, h⟩) l (by omega) bad
    obtain ⟨i, hi, before⟩ := exists_least_nat hit
    exact ⟨i, hi, before⟩

/-! ## Alternating prefixes -/

def stripe : Nat → Bool
  | 0 => false
  | i+1 => !(stripe i)

/-- The first disagreement is at bit n, so the predicted run length is n+1. -/
def Predicts (x n : Nat) : Prop :=
  (∀ i < n, x.testBit i = stripe i) ∧ x.testBit n ≠ stripe n

def Run (c : Nat → Bool) (t n : Nat) : Prop :=
  (∀ i ≤ n, c (t+i) = true) ∧ c (t+n+1) = false

private theorem stripe_step {x i : Nat} (pre : ∀ j ≤ i, x.testBit j = stripe j) :
    (L true x).testBit i = stripe i ↔ x.testBit (i+1) = stripe (i+1) := by
  have gate : (x.testBit i || rn true x i) = true := by
    cases i with
    | zero => simp [rn]
    | succ i =>
      rw [rn, pre (i+1) (by omega), pre i (by omega), stripe]
      cases stripe i <;> rfl
  rw [testBit_L, gate, show stripe (i+1) = !(stripe i) from rfl]
  cases x.testBit (i+1) <;> cases stripe i <;> decide

/-- While the shallower bits match, a bit at depth n+1 determines the head n ticks later. -/
theorem stripe_head (c : Nat → Bool) (t n : Nat)
    (black : ∀ i < n, c (t+i) = true)
    (pre : ∀ i < n, (orb c 0 t).testBit i = stripe i) :
    (orb c 0 (t+n)).testBit 0 = false ↔ (orb c 0 t).testBit n = stripe n := by
  induction n generalizing t with
  | zero => exact Iff.rfl
  | succ n ih =>
    have step (i : Nat) (hi : i ≤ n) :
        (orb c 0 (t+1)).testBit i = stripe i ↔
          (orb c 0 t).testBit (i+1) = stripe (i+1) := by
      rw [orb_succ, show c t = true from black 0 (by omega)]
      exact stripe_step (fun j hj => pre j (by omega))
    have black' (i : Nat) (hi : i < n) : c (t+1+i) = true := by
      rw [show t+1+i = t+(i+1) by omega]
      exact black (i+1) (by omega)
    have pre' (i : Nat) (hi : i < n) : (orb c 0 (t+1)).testBit i = stripe i :=
      (step i (by omega)).2 (pre (i+1) (by omega))
    rw [show t+n.succ = t+1+n by omega, ih (t+1) black' pre']
    exact step n (by omega)

private theorem stripe_prefix {c : Nat → Bool} {t n : Nat}
    (black : ∀ i ≤ n, c (t+i) = true) (ok : ∀ i < n, ¬ Failed c (t+i)) :
    ∀ i < n, (orb c 0 t).testBit i = stripe i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    apply (stripe_head c t i (fun j hj => black j (by omega))
      (fun j hj => ih j hj (by omega))).1
    have head := pass_head (black i (by omega)) (ok i hi)
    rw [Nat.add_assoc, black (i+1) (by omega)] at head
    exact head

/-- Exact test at the onset of any finite black run, with arbitrary earlier history. -/
theorem run_iff {c : Nat → Bool} {t n : Nat} (run : Run c t n) :
    (∀ i ≤ n, ¬ Failed c (t+i)) ↔ Predicts (orb c 0 t) n := by
  obtain ⟨black, stop⟩ := run
  have trace (i : Nat) (hi : i ≤ n)
      (pre : ∀ j < i, (orb c 0 t).testBit j = stripe j) :=
    stripe_head c t i (fun j hj => black j (by omega)) pre
  constructor
  · intro ok
    have pre := stripe_prefix black (fun i hi => ok i (by omega))
    refine ⟨pre, fun h => ok n (by omega) ((fail_bits _ _).2 ⟨black n (by omega), ?_⟩)⟩
    rw [stop]
    exact (trace n (by omega) pre).2 h
  · rintro ⟨pre, diff⟩ i hi bad
    have b := ((fail_bits _ _).1 bad).2
    by_cases h : i = n
    · subst i
      rw [stop] at b
      exact diff ((trace n (by omega) pre).1 b)
    · rw [Nat.add_assoc, black (i+1) (by omega)] at b
      have off := (trace i hi (fun j hj => pre j (by omega))).2 (pre i (by omega))
      exact Bool.noConfusion (off.symm.trans b)

theorem predicts_unique {x n m : Nat} (h : Predicts x n) (k : Predicts x m) : n = m := by
  by_cases hn : n < m
  · exact False.elim (h.2 (k.1 n hn))
  by_cases hm : m < n
  · exact False.elim (k.2 (h.1 m hm))
  omega

/-! ## The first two runs of length at least two -/

def Opening (c : Nat → Bool) (a : Nat) : Prop :=
  (∀ i < a, c i = false) ∧ c a = true ∧ c (a+1) = true ∧ c (a+2) = false

/-- The gap q can contain isolated black ticks. Its duration determines the row
at the next pair, so for each q at most one length n+1 is compatible. -/
def Compatible (c : Nat → Bool) : Prop :=
  ∃ a q n, Opening c a ∧ 0 < q ∧ 0 < n ∧
    (∀ i < q, c (a+2+i) = true → c (a+2+i+1) = false) ∧
    Run c (a+2+q) n ∧ Predicts (sample q 1) n

private theorem opening_row {c : Nat → Bool} {a : Nat} (op : Opening c a) :
    orb c 0 (a+2) = 3 := by
  change orb c 0 (a+1+1) = 3
  rw [orb_succ, orb_succ, op.2.2.1, op.2.1, white_start op.1] <;> decide

theorem row_at_pair {c : Nat → Bool} {a q : Nat} (op : Opening c a)
    (gap : ∀ i < q, c (a+2+i) = true → c (a+2+i+1) = false)
    (ok : ∀ i < q, ¬ Failed c (a+2+i)) : orb c 0 (a+2+q) = sample q 1 := by
  rw [Rule30DoublePulseReturns.first_return]
  induction q with
  | zero => exact opening_row op
  | succ q ih =>
    rw [Nat.add_succ, orb_succ, orb_succ, quiet_step (gap q (by omega)) (ok q (by omega)),
        ih (fun i hi => gap i (by omega)) (fun i hi => ok i (by omega))]

private theorem opening_of_pass {P a : Nat} {c : Nat → Bool}
    (ha : a < P) (on : c a = true) (white : ∀ i < a, c i = false)
    (ok : ∀ i < 2*P, ¬ Failed c i) : Opening c a := by
  cases b : c (a+1) with
  | false => exact False.elim (ok a (by omega) (zero_then_ten white on b).1)
  | true =>
    cases d : c (a+2) with
    | false => exact ⟨white, on, b, d⟩
    | true => exact False.elim (ok (a+1) (by omega) (zero_then_three white on b d).1)

theorem compatible_of_pass {P a : Nat} {c : Nat → Bool}
    (per : ∀ t, c (t+P) = c t) (ha : a < P) (op : Opening c a)
    (ok : ∀ i < 2*P, ¬ Failed c i) : Compatible c := by
  obtain ⟨white, on, next, stop⟩ := op
  have large : 2 ≤ P := by
    by_cases h : P = 1
    · have e := per (a+1)
      rw [show a+1+P = a+2 by omega, stop, next] at e
      contradiction
    omega
  have room : a+1 < P := by
    by_cases h : a+1 = P
    · have e := per 0
      rw [Nat.zero_add, ← h, next, white 0 (by omega)] at e
      contradiction
    omega
  have again : ∃ q, c (a+2+q) = true ∧ c (a+2+q+1) = true := by
    refine ⟨P-2, ?_⟩
    rw [show a+2+(P-2) = a+P by omega, show a+P+1 = a+1+P by omega, per, per]
    exact ⟨on, next⟩
  obtain ⟨q, pair, least⟩ := exists_least_nat again
  have qle : q ≤ P-2 := by
    apply Nat.le_of_not_gt
    intro h
    apply least (P-2) h
    show c (a+2+(P-2)) = true ∧ c (a+2+(P-2)+1) = true
    rw [show a+2+(P-2) = a+P by omega, show a+P+1 = a+1+P by omega, per, per]
    exact ⟨on, next⟩
  have qpos : 0 < q := by
    have e := pair.1
    cases q with
    | zero => exact False.elim (Bool.noConfusion (stop.symm.trans e))
    | succ q => omega
  have gap (i : Nat) (hi : i < q) (b : c (a+2+i) = true) : c (a+2+i+1) = false := by
    cases e : c (a+2+i+1) with
    | false => rfl
    | true => exact False.elim (least i hi ⟨b,e⟩)
  have last : c (a+2+q+(P-q-1)+1) = false := by
    rw [show a+2+q+(P-q-1)+1 = a+2+P by omega, per, stop]
  obtain ⟨n, off, prev⟩ := exists_least_nat
    (P := fun i => c (a+2+q+i+1) = false) ⟨P-q-1, last⟩
  have nle : n ≤ P-q-1 := Nat.le_of_not_gt (fun h => prev _ h last)
  have npos : 0 < n := by
    cases n with
    | zero => exact False.elim (Bool.noConfusion (off.symm.trans pair.2))
    | succ n => omega
  have run : Run c (a+2+q) n := by
    refine ⟨?_, off⟩
    intro i hi
    cases i with
    | zero => exact pair.1
    | succ i =>
      show c (a+2+q+i+1) = true
      cases b : c (a+2+q+i+1) with
      | false => exact False.elim (prev i (by omega) b)
      | true => rfl
  have op' : Opening c a := ⟨white, on, next, stop⟩
  refine ⟨a, q, n, op', qpos, npos, gap, run, ?_⟩
  have pred := (run_iff run).1 (fun i hi => ok (a+2+q+i) (by omega))
  rw [row_at_pair op' gap (fun i hi => ok (a+2+i) (by omega))] at pred
  exact pred

/-! ## A cyclic length obstruction independent of the intervening driver -/

private def EdgePair (x n : Nat) : Prop :=
  x.testBit n = true ∧ x.testBit (n+1) = true ∧ ∀ i ≥ n+2, x.testBit i = false

private theorem edge_step {x n : Nat} (e : EdgePair x n) (b : Bool) :
    EdgePair (L b x) (n+1) := by
  obtain ⟨_, top, clear⟩ := e
  refine ⟨?_, ?_, ?_⟩
  · rw [testBit_L, clear (n+1+1) (by omega), top] <;> simp
  · rw [testBit_L, clear (n+1+1+1) (by omega), clear (n+1+1) (by omega), rn, top] <;> rfl
  · intro i hi
    cases i with
    | zero => omega
    | succ i =>
      rw [testBit_L, clear (i+1+1) (by omega), clear (i+1) (by omega), rn,
          clear i (by omega)] <;> rfl

private theorem edge_pair {c : Nat → Bool} {a : Nat} (op : Opening c a) (q : Nat) :
    EdgePair (orb c 0 (a+2+q)) q := by
  induction q with
  | zero =>
    rw [Nat.add_zero, opening_row op]
    refine ⟨by decide, by decide, fun i hi => ?_⟩
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 3 < 2^2)
      (Nat.pow_le_pow_right (by decide) hi))
  | succ q ih =>
    rw [Nat.add_succ, orb_succ]
    exact edge_step ih _

/-- A stretch starting m ticks after the opening black cannot pass m+1 black
ticks, since the two highest bits are both black and cannot both match the stripe. -/
theorem later_stretch {c : Nat → Bool} {a q : Nat} (op : Opening c a)
    (black : ∀ i ≤ q+2, c (a+2+q+i) = true) :
    ∃ i < q+2, Failed c (a+2+q+i) := by
  apply Classical.byContradiction
  intro none
  have pre := stripe_prefix black (fun i hi h => none ⟨i,hi,h⟩)
  obtain ⟨lo, top, _⟩ := edge_pair op q
  rw [pre q (by omega)] at lo
  rw [pre (q+1) (by omega), stripe, lo] at top
  contradiction

/-- A black stretch can cross the period boundary and need not be maximal. -/
def Dominant (P : Nat) (c : Nat → Bool) : Prop :=
  ∃ b r, b < P ∧ P+2 < 2*r ∧ ∀ i < r, c (b+i) = true

theorem not_dominant_of_pass {P a : Nat} {c : Nat → Bool}
    (per : ∀ t, c (t+P) = c t) (ha : a < P) (op : Opening c a)
    (ok : ∀ i < 2*P, ¬ Failed c i) : ¬ Dominant P c := by
  rintro ⟨b, r, hb, long, black⟩
  have stop := op.2.2.2
  have large : 2 ≤ P := by
    by_cases h : P = 1
    · have e := per (a+1)
      rw [show a+1+P = a+2 by omega, stop, op.2.2.1] at e
      contradiction
    omega
  have start : a ≤ b := by
    apply Nat.le_of_not_gt
    intro h
    exact Bool.noConfusion ((op.1 b h).symm.trans (black 0 (by omega)))
  have outside (j : Nat) (hj : b ≤ j) (off : c j = false) : b+r ≤ j := by
    by_cases h : j < b+r
    · have e := black (j-b) (by omega)
      rw [show b+(j-b) = j by omega, off] at e
      contradiction
    omega
  have after : a+2 < b := by
    by_cases h : b ≤ a+2
    · have := outside (a+2) h stop
      omega
    omega
  have upper := outside (a+2+P) (by omega) ((per (a+2)).trans stop)
  let q := b-(a+2)
  have eq : a+2+q = b := by dsimp [q]; omega
  have len : q+2 < r := by omega
  have run (i : Nat) (hi : i ≤ q+2) : c (a+2+q+i) = true := by
    rw [eq]
    exact black i (by omega)
  obtain ⟨i, hi, bad⟩ := later_stretch op run
  exact ok (a+2+q+i) (by omega) bad

def Excluded (P : Nat) (c : Nat → Bool) : Prop := Dominant P c ∨ ¬ Compatible c

/-- Uniform two-period bound for the union of the two exclusions. -/
theorem fails_before_two_periods {P w : Nat} (hp : 0 < P) (hw : w ≠ 0) (lt : w < 2 ^ P)
    (family : Excluded P (fun u => w.testBit (u % P))) :
    ∃ l < 2*P, FirstFailure (fun u => w.testBit (u % P)) l := by
  let c := fun u => w.testBit (u % P)
  have per (t : Nat) : c (t+P) = c t := by simp only [c, Nat.add_mod_right]
  obtain ⟨a, ha, on, white⟩ := first_black hw lt
  have hit : ∃ t, t < 2*P ∧ Failed c t := by
    apply Classical.byContradiction
    intro none
    have ok (i : Nat) (hi : i < 2*P) : ¬ Failed c i := fun bad => none ⟨i,hi,bad⟩
    have op := opening_of_pass (c := c) ha on white ok
    rcases family with dom | no
    · exact not_dominant_of_pass per ha op ok dom
    · exact no (compatible_of_pass per ha op ok)
  obtain ⟨l, ⟨hl, bad⟩, least⟩ := exists_least_nat hit
  exact ⟨l, hl, bad, fun i hi h => least i hi ⟨by omega, h⟩⟩

/-- The periodic-failure hypothesis restricted to these word families. -/
theorem fails : ∀ P w, 0 < P → w ≠ 0 → w < 2 ^ P →
    Excluded P (fun u => w.testBit (u % P)) →
    ∃ l, FirstFailure (fun u => w.testBit (u % P)) l := by
  intro P w hp hw lt family
  obtain ⟨l, _, h⟩ := fails_before_two_periods hp hw lt family
  exact ⟨l, h⟩

/-- The smaller class that still needs a proof. The first pair can be the
last two ticks of a longer cyclic run crossing the phase boundary. -/
def Residual (P : Nat) (c : Nat → Bool) : Prop :=
  Paired P c ∧ Opening c 0 ∧ Compatible c ∧ ¬ Dominant P c

theorem pf_iff_residual :
    (∀ P w, 0 < P → w ≠ 0 → w < 2 ^ P →
      ∃ l, FirstFailure (fun u => w.testBit (u % P)) l) ↔
    (∀ P w, 0 < P → w ≠ 0 → w < 2 ^ P →
      Residual P (fun u => w.testBit (u % P)) →
      ∃ l, FirstFailure (fun u => w.testBit (u % P)) l) := by
  constructor
  · intro all P w hp hw lt _
    exact all P w hp hw lt
  intro rest
  apply pf_of_paired
  intro P w hp hw lt paired
  let c := fun u => w.testBit (u % P)
  have per (t : Nat) : c (t+P) = c t := by simp only [c, Nat.add_mod_right]
  obtain ⟨a, _, on, white⟩ := first_black hw lt
  change c a = true at on
  change ∀ i < a, c i = false at white
  change Paired P c at paired
  let d := fun i => c (a+i)
  have pd (t : Nat) : d (t+P) = d t := by
    show c (a+(t+P)) = c (a+t)
    rw [← Nat.add_assoc, per]
  have together : Paired P d := by
    intro t h
    show c (a+(t+1)) = true ∨ c (a+(t+(P-1))) = true
    rw [← Nat.add_assoc, ← Nat.add_assoc]
    exact paired (a+t) h
  have he := encode_period hp pd
  have nz : enc d P ≠ 0 := by
    intro e
    have b := congrFun he 0
    change (enc d P).testBit (0 % P) = c a at b
    rw [e, Nat.zero_testBit, on] at b
    contradiction
  have short := fails_before_two_periods hp nz (enc_lt d P)
  have long := rest P _ hp nz (enc_lt d P)
  rw [he] at short long
  have shifted : ∃ l, FirstFailure d l := by
    by_cases h : Excluded P d
    · obtain ⟨l, _, ff⟩ := short h
      exact ⟨l, ff⟩
    have comp : Compatible d := Classical.byContradiction (fun no => h (Or.inr no))
    have start : Opening d 0 := by
      obtain ⟨b, _, _, op, _⟩ := comp
      cases b with
      | zero => exact op
      | succ b => exact False.elim (Bool.noConfusion (on.symm.trans (op.1 0 (by omega))))
    exact long ⟨together, start, comp, fun dom => h (Or.inl dom)⟩
  obtain ⟨l, ff⟩ := shifted
  exact ⟨a+l, (white_shift (d := d) white (fun _ => rfl) l).2 ff⟩

end Ruliology.CellularAutomata.Rule30PeriodicRestartFailure
